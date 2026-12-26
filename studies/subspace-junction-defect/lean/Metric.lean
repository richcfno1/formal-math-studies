import Common


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


def edits (A T : Submodule K V) : ℤ := rk A + rk T - 2 * rk (A ⊓ T)

def rho (p q : Shape) : ℤ := size p + size q - 2 * overlap p q

theorem rho_comm (p q : Shape) : rho p q = rho q p := by
  rw [rho, rho, overlap_comm, add_comm (size p)]

theorem edits_bound (B C A T : Submodule K V) :
    rho (profile B C A) (profile B C T) ≤ edits A T := by
  have := meet_bound B C A T
  simp only [rho, profile_size, edits]
  omega

theorem nearest (A : Submodule K V) (hq : Fits B C q) :
    ∃ T, profile B C T = q ∧ edits A T = rho (profile B C A) q := by
  obtain ⟨T, he, _, h⟩ := optimal_meet A hq
  refine ⟨T, he, ?_⟩
  rw [edits, h, rho, profile_size, ← he, profile_size]

theorem rho_formula (p q : Shape) :
    rho p q = |p.k-q.k| + |p.o-q.o| +
      max (|(p.b+p.d)-(q.b+q.d)| + |p.c-q.c|)
          (|(p.c+p.d)-(q.c+q.d)| + |p.b-q.b|) := by
  have aux (x y : ℤ) : |x-y| = x+y-2*min x y := by
    rw [abs_eq_max_neg]
    omega
  rw [rho, overlap_formula, aux, aux, aux, aux, aux, aux]
  unfold size
  omega

theorem rho_nonneg (p q : Shape) : 0 ≤ rho p q := by
  have h := pivot_below p q
  have := size_mono h.1
  have := size_mono h.2
  unfold rho overlap
  omega

theorem rho_order (p q : Shape) : rho p q = size q - size p ↔ Below p q := by
  have h := pivot_below p q
  have := size_mono h.1
  constructor
  · intro he
    unfold rho overlap at he
    have e := below_eq h.1 (by omega)
    rw [← e]
    exact h.2
  · intro hq
    have hu := overlap_upper (below_self p) hq
    unfold rho overlap at *
    omega

theorem rho_eq_zero (p q : Shape) : rho p q = 0 ↔ p = q := by
  constructor
  · intro he
    obtain ⟨hp, hq⟩ := pivot_below p q
    have := size_mono hp
    have := size_mono hq
    unfold rho overlap at he
    exact (below_eq hp (by omega)).symm.trans (below_eq hq (by omega))
  · rintro rfl
    rw [(rho_order p p).mpr (below_self p), sub_self]

theorem rho_triangle (p q r : Shape) : rho p r ≤ rho p q + rho q r := by
  have tri (x y z : ℤ) : |x-z| ≤ |x-y| + |y-z| := by
    simp only [abs_eq_max_neg]
    omega
  have := tri p.k q.k r.k
  have := tri p.o q.o r.o
  have := tri p.b q.b r.b
  have := tri p.c q.c r.c
  have := tri (p.b+p.d) (q.b+q.d) (r.b+r.d)
  have := tri (p.c+p.d) (q.c+q.d) (r.c+r.d)
  simp only [rho_formula]
  omega

theorem edits_order (A T : Submodule K V) : edits A T = rk T - rk A ↔ A ≤ T := by
  constructor
  · intro he
    unfold edits at he
    have e : rk A ≤ rk (A ⊓ T) := by omega
    unfold rk at e
    exact (inf_eq_left.mp (eq_of_le_of_finrank_le inf_le_left (by exact_mod_cast e)))
  · intro h
    rw [edits, inf_eq_left.mpr h]
    omega

theorem edits_triangle (A S T : Submodule K V) : edits A T ≤ edits A S + edits S T := by
  have := rk_mono (sup_le (inf_le_right : A ⊓ S ≤ S) (inf_le_left : S ⊓ T ≤ S))
  have := rk_mono (inf_le_inf (inf_le_left : A ⊓ S ≤ A) (inf_le_right : S ⊓ T ≤ T))
  have := rk_mod (A ⊓ S) (S ⊓ T)
  unfold edits
  omega

/-- A sequence can be lifted from a prescribed initial point.
Every consecutive pair is simultaneously optimal. -/
theorem lift_path (P : ℕ → Shape) (h : ∀ n, Fits B C (P n)) (ha : profile B C A = P 0) :
    ∃ U : ℕ → Submodule K V, U 0 = A ∧ (∀ n, profile B C (U n) = P n) ∧
      ∀ n, edits (U n) (U (n+1)) = rho (P n) (P (n+1)) := by
  choose next hp he using fun n (S : Submodule K V) => nearest S (h (n+1))
  let U : ℕ → Submodule K V := Nat.rec A next
  have hh : ∀ n, profile B C (U n) = P n := by
    rintro (_ | n)
    · exact ha
    · exact hp n (U n)
  exact ⟨U, rfl, hh, fun n => by rw [← hh n]; exact he n (U n)⟩

theorem geodesic_path (P : ℕ → Shape) (h : ∀ n, Fits B C (P n)) (ha : profile B C A = P 0)
    (hg : ∀ i j, i ≤ j → rho (P i) (P (j+1)) = rho (P i) (P j) + rho (P j) (P (j+1))) :
    ∃ U : ℕ → Submodule K V, U 0 = A ∧ (∀ n, profile B C (U n) = P n) ∧
      ∀ i j, i ≤ j → edits (U i) (U j) = rho (P i) (P j) := by
  obtain ⟨U, hu, hp, he⟩ := lift_path P h ha
  refine ⟨U, hu, hp, ?_⟩
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => rw [edits, inf_idem, (rho_eq_zero _ _).mpr rfl]; omega
  | succ j hj ih =>
    have hl := edits_bound B C (U i) (U (j+1))
    rw [hp, hp] at hl
    apply le_antisymm _ hl
    rw [hg i j hj, ← ih, ← he]
    exact edits_triangle _ _ _

end Junction
