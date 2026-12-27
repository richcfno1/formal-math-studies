import Recursion

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

theorem reversed (a : ℕ → ℝ) (h : i+j = n) : P a n i = Q a n j := by
  induction n generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi,hj,P,Q,pair]
  | succ n ih =>
    rw [stepP,stepQ]
    have h1 : up (P a n) i = Q a n j := by
      cases i with
      | zero => rw [up,(support a (by omega : n < j)).2]
      | succ i => exact ih (by omega)
    have h2 : up (P a n) j = Q a n i := by
      cases j with
      | zero => rw [up,(support a (by omega : n < i)).2]
      | succ j => exact ih (by omega)
    rw [h1,h2]

theorem reflect_row (m a : ℕ → ℝ) (h : j+k = n) :
    row m (Q a n) n j = row m (P a n) n k := by
  unfold row
  rw [← sum_range_reflect (fun i => P a n i * m (lag i k))]
  refine sum_congr rfl (fun i hi => ?_)
  have := mem_range.mp hi
  rw [reversed a (show (n+1-1-i)+i = n by omega),show lag (n+1-1-i) k = lag i j by
    unfold lag; omega]

theorem shifted (m p : ℕ → ℝ) (n k : ℕ) :
    row m (up p) (n+1) (k+1) = row m p n k := by
  unfold row
  rw [sum_range_succ']
  simp [up,lag]

theorem rowP (m a : ℕ → ℝ) (n k : ℕ) :
    row m (P a (n+1)) (n+1) k =
      row m (up (P a n)) (n+1) k + a n * row m (Q a n) n k := by
  unfold row
  simp only [stepP,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [sum_range_succ (fun i => Q a n i * m (lag i k)) (n+1),
    (support a (Nat.lt_succ_self n)).2,zero_mul,add_zero]

theorem rowQ (m a : ℕ → ℝ) (n k : ℕ) :
    row m (Q a (n+1)) (n+1) k =
      row m (Q a n) n k + a n * row m (up (P a n)) (n+1) k := by
  unfold row
  simp only [stepQ,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [sum_range_succ (fun i => Q a n i * m (lag i k)) (n+1),
    (support a (Nat.lt_succ_self n)).2,zero_mul,add_zero]

theorem shorter (h : Fit m a n) (hle : k ≤ n) : Fit m a k :=
  ⟨h.1,fun j hj => h.2 j (by omega)⟩

theorem orthogonal (h : Fit m a n) :
    row m (Q a n) n 0 = D a n ∧ ∀ j < n, row m (P a n) n j = 0 := by
  induction n with
  | zero => simp [row,Q,pair,seed,D,lag,h.1]
  | succ n ih =>
    obtain ⟨he,ho⟩ := ih (shorter h (Nat.le_succ n))
    have hm := h.2 n (by omega)
    constructor
    · rw [rowQ,he,D]
      rw [eq_neg_of_add_eq_zero_left hm]
      ring
    · intro j hj
      rw [rowP]
      cases j with
      | zero => rwa [he]
      | succ k =>
        rw [shifted,ho k (by omega),reflect_row m a (show k+1+(n-(k+1)) = n by omega),
          ho _ (by omega),mul_zero,zero_add]

theorem last_column (h : Fit m a (n+1)) :
    row m (Q a n) n (n+1) = -(a n * D a n) := by
  have hz := (orthogonal h).2 0 (by omega)
  rw [← reflect_row m a (show n+1+0 = n+1 by omega),rowQ,shifted,
    ← reflect_row m a (show 0+n = n by omega),
    (orthogonal (shorter h (Nat.le_succ n))).1] at hz
  exact eq_neg_of_add_eq_zero_left hz

end Echo
