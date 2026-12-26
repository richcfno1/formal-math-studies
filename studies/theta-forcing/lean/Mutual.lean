import Applications

/-! The two endpoint marginals account for twice the degree entropy.
The remainder is mutual information. -/

namespace Theta
open Real

variable {V : Type} [Fintype V]

theorem degree_marginal (W : Host V) (hp : 0 < p W) :
    (avg fun x => (deg W x / p W) * log (deg W x / p W)) = degKL W := by
  have he (x : V) : (deg W x / p W) * log (deg W x / p W) =
      (deg W x * log (deg W x) - deg W x * log (p W)) / p W := by
    by_cases h : deg W x = 0
    · simp [h]
    rw [log_div h hp.ne']
    ring
  simp only [he]
  simp only [div_eq_mul_inv, avg_mul_right, avg_sub, degKL, stat]
  rfl

/-- Relative entropy dominates the sum of the two marginal entropies.
The tangent is used only on the positive support of the joint law. -/
theorem joint_ge_twice [Nonempty V] (W : Host V) (s : Spine) (hp : 0 < p W) :
    2 * degKL W ≤ jointKL W s := by
  let d := fun x => deg W x / p W
  let q := joint W s
  have hd (x : V) : 0 ≤ d x := div_nonneg (deg_lo W x) hp.le
  have hm : avg d = 1 := by
    simp only [d, div_eq_mul_inv, avg_mul_right]
    exact mul_inv_cancel₀ hp.ne'
  have hrow (x : V) : (avg fun y => q x y) = d x := joint_row W s x
  have hcol (y : V) : (avg fun x => q x y) = d y := joint_col W s y
  have h (x y : V) :
      q x y * log (d x) + q x y * log (d y) + q x y - d x * d y ≤
        q x y * log (q x y) := by
    have hq : 0 ≤ q x y := joint_nonneg W s x y
    rcases hq.eq_or_lt with hz | hz
    · simpa [← hz] using mul_nonneg (hd x) (hd y)
    have hx : 0 < d x := by
      rw [← hrow]
      exact avg_pos_at (joint_nonneg W s x) (x := y) hz
    have hy : 0 < d y := by
      rw [← hcol]
      exact avg_pos_at (fun u => joint_nonneg W s u y) (x := x) hz
    have ht := log_tangent hz (mul_pos hx hy)
    rw [log_mul hx.ne' hy.ne'] at ht
    linarith only [ht]
  have h₁ : (avg fun x => avg fun y => q x y * log (d x)) = degKL W := by
    simp only [avg_mul_right, hrow]
    exact degree_marginal W hp
  have h₂ : (avg fun x => avg fun y => q x y * log (d y)) = degKL W := by
    rw [avg_swap]
    simp only [avg_mul_right, hcol]
    exact degree_marginal W hp
  have h₃ : (avg fun x => avg fun y => d x * d y) = 1 := by
    simp only [avg_mul, hm, mul_one]
  have ht := avg_mono fun x => avg_mono fun y => h x y
  simp only [avg_sub, avg_add, h₁, h₂, h₃, hrow, hm] at ht
  rw [two_mul]
  simpa only [add_sub_cancel_right, jointKL, q] using ht

end Theta
