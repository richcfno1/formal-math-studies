import Support

namespace Water
open Finset
variable {N i k m : ℕ} {F : ℕ → ℝ}

theorem even_strict (P : Profile N F) (p : i+(2*k+2) ≤ N) :
    delta F (2*k+2) i < 0 ↔ 0 < P.a (min i (N-(i+(2*k+2)))) (2*k+2) := by
  rw [P.even_formula p]
  by_cases u : i ≤ N-(i+(2*k+2))
  · rw [min_eq_left u]
    have s := P.antitone (k := 2*k+2) u (by omega)
    have h := P.nonneg _ _ (show N-(i+(2*k+2))+(2*k+2) ≤ N by omega)
    constructor <;> intro q <;> linarith
  · rw [min_eq_right (le_of_not_ge u)]
    have s := P.antitone (le_of_not_ge u) p
    have h := P.nonneg _ _ p
    constructor <;> intro q <;> linarith

theorem odd_strict (P : Profile N F) (p : 2*i+(2*k+1) < N) :
    0 < delta F (2*k+1) i ↔ 0 < P.a i (2*k+2) := by
  rw [odd_gap P p.le,sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨j,h,t⟩
      rw [mem_range] at h
      exact t.trans_le (P.antitone (by omega) (by omega))
    · intro h
      exact ⟨0,mem_range.mpr (by omega),h⟩
  · intro j h
    rw [mem_range] at h
    exact P.nonneg _ _ (by omega)

variable {w : Weight (N+1) m} {u : ℕ → ℝ}

theorem even_exact (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (l : Monotone u)
    (p : i+(2*k+2) ≤ N) :
    delta (transform w u) (2*k+2) i < 0 ↔
      ∃ q, Possible w u q ∧ 2*k+2 ≤ q ∧ min i (N-(i+(2*k+2))) + q ≤ N := by
  rw [even_strict (combined e a l) p]
  exact available e a l (by omega)

theorem odd_exact (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (l : Monotone u)
    (p : 2*i+(2*k+1) < N) :
    0 < delta (transform w u) (2*k+1) i ↔
      ∃ q, Possible w u q ∧ 2*k+2 ≤ q ∧ i+q ≤ N := by
  rw [odd_strict (combined e a l) p]
  exact available e a l (by omega)

theorem rise (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) (l : Monotone u)
    (p : 2*i+1 < N) :
    transform w u i < transform w u (i+1) ↔
      ∃ q, Possible w u q ∧ 2 ≤ q ∧ i+q ≤ N := by
  have y := odd_exact (k := 0) (i := i) e a l (by omega)
  exact sub_pos.symm.trans y

end Water
