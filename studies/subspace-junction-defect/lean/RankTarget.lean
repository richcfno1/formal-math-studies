import Defect
import Sharp


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


theorem same_defect_down (A B C : Submodule K V) {m : ℤ} (hl : defect A B C ≤ m)
    (hu : m ≤ rk A) :
    ∃ T, T ≤ A ∧ rk T = m ∧ defect T B C = defect A B C := by
  let p := profile B C A
  let u : Shape := ⟨p.k,p.o,p.b,p.c,0⟩
  have h : Good p := profile_good B C A
  have hg : Good u := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, le_rfl⟩
  have hs : size p = rk A := profile_size B C A
  change p.d ≤ m at hl
  obtain ⟨x, hx, he⟩ := fill _ (chart_nonneg hg false) (m := m-p.d) (by omega) (by
    rw [chart_sum]; simp only [size, u] at hs ⊢; omega)
  let z := flat x
  let q : Shape := ⟨z.k,z.o,z.b,z.c,p.d⟩
  have hz : Good z := flat_good (fun i => (hx i).1)
  have hb : Below z u := flat_le rfl (fun i => (hx i).2)
  have hh : Good q := ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, h.2.2.2.2⟩
  have hq : Below q p := by simp only [q, u, Below] at hb ⊢; omega
  have hf : Fits B C q := ⟨hh, below_trans hq (profile_fits B C A).2⟩
  obtain ⟨T, ht, et⟩ := restrict_to (A := A) hf hq
  refine ⟨T, ht, ?_, by rw [defect, et]; rfl⟩
  rw [← profile_size B C T, et]
  have h1 : size z = m - p.d := (flat_sum x).trans he
  have h2 : z.d = 0 := rfl
  simp only [size, q] at h1 ⊢
  omega

theorem dual_defect (A B C : Submodule K V) :
    defect A.dualAnnihilator B.dualAnnihilator C.dualAnnihilator = defect A B C := by
  rw [defect, dual_profile]
  rfl

theorem same_defect_up (A B C : Submodule K V) {m : ℤ} (hl : rk A ≤ m)
    (hu : m ≤ rk (⊤ : Submodule K V) - defect A B C) :
    ∃ T, A ≤ T ∧ rk T = m ∧ defect T B C = defect A B C := by
  have := rk_ann A
  obtain ⟨U, hu', h1, h2⟩ := same_defect_down A.dualAnnihilator B.dualAnnihilator C.dualAnnihilator
    (m := rk (⊤ : Submodule K V) - m) (by rw [dual_defect]; omega) (by omega)
  refine ⟨U.dualCoannihilator, ?_, ?_, ?_⟩
  · rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact hu'
  · have h := rk_ann U.dualCoannihilator
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq, h1] at h
    omega
  · rw [← dual_defect U.dualCoannihilator, Subspace.dualCoannihilator_dualAnnihilator_eq,
      h2, dual_defect]

theorem defect_le_rank (A B C : Submodule K V) : defect A B C ≤ rk A := by
  have hg := profile_good B C A
  rw [← profile_size B C A, defect]
  unfold Good at hg
  unfold size
  omega

theorem defect_caps (A B C : Submodule K V) :
    defect A B C ≤ rk A ∧ rk A ≤ rk (⊤ : Submodule K V) - defect A B C := by
  have h := defect_le_rank A.dualAnnihilator B.dualAnnihilator C.dualAnnihilator
  rw [dual_defect] at h
  have := rk_ann A
  exact ⟨defect_le_rank A B C, by omega⟩

variable {x y e m : ℤ}

theorem adjust_rank (B C : Submodule K V) (h : Budget A T x y)
    (bal : rk A - x = m - y) (hl : defect T B C ≤ m)
    (hu : m ≤ rk (⊤ : Submodule K V) - defect T B C) :
    ∃ S, Budget A S x y ∧ rk S = m ∧ defect S B C = defect T B C := by
  rcases le_total m (rk T) with hd | hi
  · obtain ⟨S, hs, he, hg⟩ := same_defect_down T B C hl hd
    refine ⟨S, ?_, he, hg⟩
    have h1 := slice_mono hs (le_top : A ≤ (⊤ : Submodule K V))
    rw [inf_top_eq, inf_top_eq] at h1
    simp only [Budget, loss, inf_comm A S] at h ⊢
    omega
  · obtain ⟨S, hs, he, hg⟩ := same_defect_up T B C hi hu
    refine ⟨S, ?_, he, hg⟩
    have h1 := rk_mono (inf_le_inf (le_refl A) hs)
    simp only [Budget, loss, inf_comm S A] at h ⊢
    omega

/-- Effective directed budgets at a prescribed output rank. -/
def RankedWindow (f p : Shape) (x y m e : ℤ) : Prop :=
  size p - x ≤ m ∧ m ≤ size p + y ∧ e ≤ m ∧ m ≤ size f - e ∧
    Window f p (min x (y+size p-m)) (min y (x+m-size p)) e

theorem frame_size (B C : Submodule K V) : size (frame B C) = rk (⊤ : Submodule K V) := by
  rw [← profile_top, profile_size]

theorem rank_and_defect (A B C : Submodule K V) (hx : 0 ≤ x) (hy : 0 ≤ y) (m e : ℤ) :
    (∃ T, Budget A T x y ∧ rk T = m ∧ defect T B C = e) ↔
      RankedWindow (frame B C) (profile B C A) x y m e := by
  unfold RankedWindow
  rw [profile_size, frame_size]
  constructor
  · rintro ⟨T, h, rfl, rfl⟩
    have hl := rk_mono (inf_le_left : A ⊓ T ≤ A)
    have hr := rk_mono (inf_le_right : A ⊓ T ≤ T)
    refine ⟨?_, ?_, (defect_caps T B C).1, (defect_caps T B C).2, budget_window B C ?_⟩ <;>
      simp only [Budget, loss, inf_comm T A] at h ⊢ <;> omega
  · rintro ⟨hl, hr, hi, hj, h⟩
    obtain ⟨T, ht, et⟩ := (defect_range A B C (x := min x (y+rk A-m))
      (y := min y (x+m-rk A)) (by omega) (by omega) e).mpr h
    obtain ⟨S, hs, he, hg⟩ := adjust_rank B C ht (m := m) (by omega) (et ▸ hi) (et ▸ hj)
    exact ⟨S, ⟨hs.1.trans (min_le_left ..), hs.2.trans (min_le_left ..)⟩, he, hg.trans et⟩

end Junction
