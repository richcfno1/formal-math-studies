import Inverse

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

theorem transfer_fit (h : Fit m a n) (he : ∀ j ≤ n, m j = v j) : Fit v a n := by
  refine ⟨(he 0 (by omega)).symm.trans h.1,fun j hj => ?_⟩
  have hu : row v (up (P a j)) (j+1) 0 = row m (up (P a j)) (j+1) 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [← he _ (lag_bound (by have := mem_range.mp hi; omega) (by omega))]
  rw [hu]
  exact h.2 j hj

theorem leading_row (m a : ℕ → ℝ) (n : ℕ) :
    row m (up (P a n)) (n+1) 0 = row m (up (P a n)) n 0 + m (n+1) := by
  unfold row
  rw [sum_range_succ _ (n+1),up,leading,one_mul,show lag (n+1) 0 = n+1 by unfold lag; omega]

theorem realize (a : ℕ → ℝ) (n : ℕ) : ∃ m, Fit m a n := by
  induction n with
  | zero => exact ⟨fun _ => 1,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    let v := fun i => if i = n+1 then -a n * D a n - row m (up (P a n)) n 0 else m i
    have he : ∀ i ≤ n, m i = v i := fun i hi => (ite_eq_right (by omega)).symm
    have ht := transfer_fit hm he
    refine ⟨v,ht.1,fun j hj => ?_⟩
    by_cases h : j = n
    · subst j
      have hr : row v (up (P a n)) n 0 = row m (up (P a n)) n 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← he _ (lag_bound (by have := mem_range.mp hi; omega) (by omega))]
      rw [leading_row,hr,show v (n+1) = _ from ite_eq_left rfl]
      ring
    · exact ht.2 j (by omega)

theorem unique_moments (h : Fit m a n) (g : Fit v a n) : ∀ j ≤ n, m j = v j := by
  induction n with
  | zero =>
    intro j hj
    rw [show j = 0 by omega,h.1,g.1]
  | succ n ih =>
    have he := ih (shorter h (Nat.le_succ n)) (shorter g (Nat.le_succ n))
    intro j hj
    by_cases hj' : j = n+1
    · subst j
      have hr : row v (up (P a n)) n 0 = row m (up (P a n)) n 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← he _ (lag_bound (by have := mem_range.mp hi; omega) (by omega))]
      have h1 := h.2 n (by omega)
      have h2 := g.2 n (by omega)
      rw [leading_row] at h1 h2
      linarith
    · exact he j (by omega)

theorem pd_equiv (hm : m 0 = 1) :
    Positive m n ↔ ∃ a, Fit m a n ∧ ∀ i < n, |a i| < 1 :=
  ⟨fun h => ⟨_,decode_positive hm h⟩,fun ⟨_,h,g⟩ => positive_of_fit h g⟩

end Echo
