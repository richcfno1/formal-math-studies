import Differences

namespace Water

def Signs (N : ℕ) (F : ℕ → ℝ) :=
  (∀ i, i ≤ N → F i = F (N-i)) ∧
  (∀ i k, i + (2*k+2) ≤ N → delta F (2*k+2) i ≤ 0) ∧
  (∀ i k, i + (2*k+1) ≤ N →
    (2*i+(2*k+1) < N → 0 ≤ delta F (2*k+1) i) ∧
    (2*i+(2*k+1) = N → delta F (2*k+1) i = 0) ∧
    (N < 2*i+(2*k+1) → delta F (2*k+1) i ≤ 0))

def StrictSigns (N : ℕ) (F : ℕ → ℝ) :=
  (∀ i, i ≤ N → F i = F (N-i)) ∧
  (∀ i k, i + (2*k+2) ≤ N → delta F (2*k+2) i < 0) ∧
  (∀ i k, i + (2*k+1) ≤ N →
    (2*i+(2*k+1) < N → 0 < delta F (2*k+1) i) ∧
    (2*i+(2*k+1) = N → delta F (2*k+1) i = 0) ∧
    (N < 2*i+(2*k+1) → delta F (2*k+1) i < 0))

variable {N i j : ℕ} {F : ℕ → ℝ}

namespace Profile
variable (P : Profile N F)

include P in
theorem signs : Signs N F := by
  refine ⟨fun _ h => P.symmetry h,?_,?_⟩
  · intro i k h
    rw [P.even_formula h]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (P.nonneg _ _ h)).trans (P.nonneg _ _ (by omega)))
  · intro i k h
    rw [P.odd_formula h]
    refine ⟨fun p => sub_nonneg.mpr (P.antitone (by omega) (by omega)),?_,
      fun p => sub_nonpos.mpr (P.antitone (by omega) (by omega))⟩
    intro p
    rw [show N-(i+(2*k+1)) = i by omega,sub_self]

theorem strict (a : P.Positive) : StrictSigns N F := by
  refine ⟨fun _ h => P.symmetry h,?_,?_⟩
  · intro i k h
    rw [P.even_formula h]
    exact sub_neg.mpr ((neg_neg_of_pos (a _ _ h)).trans (a _ _ (by omega)))
  · intro i k h
    rw [P.odd_formula h]
    refine ⟨fun p => sub_pos.mpr (P.decreasing a (by omega) (by omega)),?_,
      fun p => sub_neg.mpr (P.decreasing a (by omega) (by omega))⟩
    intro p
    rw [show N-(i+(2*k+1)) = i by omega,sub_self]

end Profile

theorem StrictSigns.grow (a : StrictSigns N F) (h : i < j) (p : 2*j ≤ N) :
    F i < F j := by
  induction j, h using Nat.le_induction with
  | base =>
    have t := (a.2.2 i 0 (by omega)).1 (by omega)
    exact sub_pos.mp t
  | succ j _ ih =>
    have t := (a.2.2 j 0 (by omega)).1 (by omega)
    exact (ih (by omega)).trans (sub_pos.mp t)

theorem StrictSigns.compare (a : StrictSigns N F) (u : i ≤ N) (v : j ≤ N) :
    F i < F j ↔ min i (N-i) < min j (N-j) := by
  have e (x) (t : x ≤ N) : F x = F (min x (N-x)) := by
    by_cases k : x ≤ N-x
    · rw [min_eq_left k]
    · rw [min_eq_right (by omega)]
      exact a.1 x t
  rw [e i u,e j v]
  constructor
  · intro h
    rcases lt_trichotomy (min i (N-i)) (min j (N-j)) with g|g|g
    · exact g
    · rw [g] at h
      exact (lt_irrefl _ h).elim
    · exact (h.not_ge (a.grow g (by omega)).le).elim
  · intro h
    exact a.grow h (by omega)

end Water
