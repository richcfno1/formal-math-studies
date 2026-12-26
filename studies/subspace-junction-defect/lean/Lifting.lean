import LineMoves
import Mathlib.LinearAlgebra.Dual.Lemmas


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


/-- Comparable profiles differing by one in size can be joined by a line.
This auxiliary form picks the next step toward any comparable target. -/
theorem next_extension (hq : Fits B C q) (hle : Below (profile B C A) q)
    (hs : size (profile B C A) < size q) :
    ∃ S, A ≤ S ∧ Below (profile B C S) q ∧ size (profile B C S) = size (profile B C A) + 1 := by
  have aux {w l r h : ℤ} (he : ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) w l r h)
      (gl : Below (step (profile B C A) w l r h) q) :
      ∃ S, A ≤ S ∧ Below (profile B C S) q ∧ size (profile B C S) = size (profile B C A) + 1 := by
    obtain ⟨S, hh, e⟩ := he
    exact ⟨S, hh, by rw [e]; exact gl, by rw [e, step_size]⟩
  have hd : (frame B C).d = 0 := rfl
  simp only [Fits, Good, Below] at hq hle
  unfold size at hs
  by_cases h : (profile B C A).k < q.k
  · apply aux (grow_core (by omega))
    simp only [Below, step]; omega
  by_cases g : (profile B C A).o < q.o
  · apply aux (grow_out (by omega))
    simp only [Below, step]; omega
  by_cases i : q.d < (profile B C A).d
  · apply aux (split_diag (by omega))
    simp only [Below, step]; omega
  by_cases j : (profile B C A).b < q.b
  · apply aux (grow_left (by omega))
    simp only [Below, step]; omega
  by_cases l : (profile B C A).c < q.c
  · apply aux (grow_right (by omega))
    simp only [Below, step]; omega
  apply aux (grow_diag (by omega) (by omega))
  simp only [Below, step]; omega

theorem extend (hq : Fits B C q) (hle : Below (profile B C A) q) :
    ∃ S, A ≤ S ∧ profile B C S = q := by
  suffices ∀ n : ℕ, size q - size (profile B C A) ≤ n →
      ∃ S, A ≤ S ∧ profile B C S = q from this (size q - size (profile B C A)).toNat (by omega)
  intro n
  induction n generalizing A with
  | zero => exact fun h => ⟨A, le_rfl, below_eq hle (by omega)⟩
  | succ n ih =>
    intro h
    by_cases he : size q ≤ size (profile B C A)
    · exact ⟨A, le_rfl, below_eq hle he⟩
    obtain ⟨S, hh, g, e⟩ := next_extension hq hle (by omega)
    obtain ⟨T, hl, ht⟩ := ih g (by omega)
    exact ⟨T, le_trans hh hl, ht⟩

theorem realized_iff : (∃ A, profile B C A = p) ↔ Fits B C p := by
  constructor
  · rintro ⟨A, rfl⟩
    exact profile_fits B C A
  · intro h
    have g := h.1
    obtain ⟨A, _, e⟩ := extend (A := ⊥) h (by
      rw [profile_bot]
      simp only [Below]
      unfold Good at g
      omega)
    exact ⟨A, e⟩

def mirror (f p : Shape) : Shape :=
  ⟨f.o-p.o, f.k-p.k, f.c-p.c-p.d, f.b-p.b-p.d, p.d⟩

theorem mirror_inj (f : Shape) (h : mirror f p = mirror f q) : p = q := by
  have hk := congrArg Shape.k h
  have ho := congrArg Shape.o h
  have hb := congrArg Shape.b h
  have hc := congrArg Shape.c h
  have hd := congrArg Shape.d h
  simp only [mirror] at hk ho hb hc hd
  apply shape_ext <;> omega

theorem mirror_rev (f : Shape) (h : Below p q) : Below (mirror f q) (mirror f p) := by
  simp only [Below, mirror] at *
  omega

theorem rk_ann (A : Submodule K V) :
    rk A + rk A.dualAnnihilator = rk (⊤ : Submodule K V) := by
  unfold rk
  rw [finrank_top]
  exact_mod_cast Subspace.finrank_add_finrank_dualAnnihilator_eq A

theorem dual_profile (B C A : Submodule K V) :
    profile B.dualAnnihilator C.dualAnnihilator A.dualAnnihilator =
    mirror (frame B C) (profile B C A) := by
  have := rk_ann A
  have := rk_ann (A ⊔ B)
  have := rk_ann (A ⊔ C)
  have := rk_ann (A ⊔ (B ⊓ C))
  have := rk_ann (A ⊔ (B ⊔ C))
  have := rk_mod A B
  have := rk_mod A C
  have := rk_mod A (B ⊓ C)
  have := rk_mod A (B ⊔ C)
  have := rk_mod B C
  apply shape_ext <;>
    simp only [profile, mirror, frame, ← Subspace.dualAnnihilator_inf_eq,
      ← dualAnnihilator_sup_eq] <;> omega

theorem dual_frame (B C : Submodule K V) :
    frame B.dualAnnihilator C.dualAnnihilator = mirror (frame B C) ⟨0,0,0,0,0⟩ := by
  have e := dual_profile B C ⊥
  rw [dualAnnihilator_bot, profile_top, profile_bot] at e
  exact e

theorem dual_fits (hp : Fits B C p) :
    Fits B.dualAnnihilator C.dualAnnihilator (mirror (frame B C) p) := by
  have : (frame B C).d = 0 := rfl
  simp only [Fits, dual_frame, Good, Below, mirror] at hp ⊢
  omega

theorem restrict_to (hq : Fits B C q) (hle : Below q (profile B C A)) :
    ∃ S, S ≤ A ∧ profile B C S = q := by
  obtain ⟨T, ht, he⟩ := extend (A := A.dualAnnihilator) (dual_fits hq)
    (by rw [dual_profile]; exact mirror_rev _ hle)
  refine ⟨T.dualCoannihilator, ?_, ?_⟩
  · rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact ht
  · apply mirror_inj (frame B C)
    rw [← dual_profile, Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact he

end Junction
