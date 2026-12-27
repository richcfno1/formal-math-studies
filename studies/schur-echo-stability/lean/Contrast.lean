import Rows

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

def form (m p q : ℕ → ℝ) (n k : ℕ) :=
  ∑ i ∈ range (n+1), p i * row m q k i

theorem swap (m p q : ℕ → ℝ) (n k : ℕ) : form m p q n k = form m q p k n := by
  unfold form row
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  rw [symmetric i j]
  ring

theorem annihilate (h : Fit m a (n+1)) (q : ℕ → ℝ) :
    form m (P a (n+1)) q (n+1) n = 0 := by
  rw [swap]
  apply sum_eq_zero
  intro i hi
  rw [(orthogonal h).2 i (mem_range.mp hi),mul_zero]

theorem evaluate (h : Fit m b (n+1)) (a : ℕ → ℝ) :
    form m (P a (n+1)) (Q b n) (n+1) n = (a n - b n) * D b n := by
  obtain ⟨hd,ho⟩ := orthogonal (shorter h (Nat.le_succ n))
  unfold form
  rw [sum_range_succ,leading,last_column h,sum_range_succ',constantTerm,hd]
  have hz : ∑ i ∈ range n, P a (n+1) (i+1) * row m (Q b n) n (i+1) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [reflect_row m b (show i+1+(n-(i+1)) = n by omega),ho _ (by omega),mul_zero]
  rw [hz]
  ring

theorem difference (v m p q : ℕ → ℝ) (n k : ℕ) :
    form (fun i => v i - m i) p q n k = form v p q n k - form m p q n k := by
  simp only [form,row,mul_sub,sum_sub_distrib]

theorem scale (ε : ℝ) (w p q : ℕ → ℝ) (n k : ℕ) :
    form (fun i => ε * w i) p q n k = ε * form w p q n k := by
  unfold form row
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem contrast (ha : Fit m a (n+1)) (hb : Fit v b (n+1)) :
    (a n - b n) * D b n =
    form (fun i => v i - m i) (P a (n+1)) (Q b n) (n+1) n := by
  rw [difference,annihilate ha,sub_zero,evaluate hb]

theorem directed (ha : Fit m a (n+1)) (hb : Fit (fun i => m i + ε*w i) b (n+1)) :
    (a n - b n) * D b n = ε * form w (P a (n+1)) (Q b n) (n+1) n := by
  simpa only [add_sub_cancel_left,scale] using contrast ha hb

end Echo
