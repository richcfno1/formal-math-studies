import Kernel
import TreeEntropy

/-! A second-order tangent inequality keeps two separate error terms. -/

namespace Theta
noncomputable section

/-- For integer moments the quadratic remainder has coefficient one all
the way down to zero, without a lower bound on the variable x. -/
theorem quadratic_tangent {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (m : ℕ) :
    b ^ m * ((x - b)^2 + (m + 2 : ℝ) * b * (x - b)) ≤ x ^ (m + 2) - b ^ (m + 2) := by
  induction m with
  | zero => norm_num; linarith
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ b m, pow_succ x (m + 2), pow_succ b (m + 2)]
    have h := mul_nonneg (pow_nonneg hb m) (sq_nonneg (x - b))
    have h' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h
    rw [pow_add b m 2] at ih ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hx, mul_nonneg hx h,
      mul_nonneg hb h, mul_nonneg hb h']

def size (s : Spine) := len s + extra s

variable {V : Type} [Fintype V]

def fluct (W : Host V) (s : Spine) :=
  hs (fun x y => kernel W s x y - p W ^ size s)

def surplus (W : Host V) (s : Spine) (m : ℕ) :=
  moment W s (m + 2) - (p W ^ size s) ^ (m + 2)

theorem fluct_nonneg (W : Host V) (s : Spine) : 0 ≤ fluct W s := hs_nonneg _

variable [Nonempty V]

theorem moment_tangent (W : Host V) (s : Spine) (m : ℕ) :
    (p W ^ size s) ^ m * (fluct W s +
      (m + 2 : ℝ) * p W ^ size s * (avg (root W (treeOf s)) - p W ^ size s)) ≤
      surplus W s m := by
  have h := avg_mono fun x => avg_mono fun y =>
    quadratic_tangent (kernel_lo W s x y) (pow_nonneg (p_lo W) (size s)) m
  simp only [avg_mul, avg_add, avg_sub, avg_const, kernel_root] at h
  rw [fluct, hs_rows]
  exact h

theorem surplus_lower (W : Host V) (s : Spine) (m : ℕ) :
    (p W ^ size s) ^ m * fluct W s ≤ surplus W s m := by
  have h := tree_lower W (treeOf s)
  rw [tree_edges] at h
  refine le_trans ?_ (moment_tangent W s m)
  have hp := p_lo W
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr h))) (by positivity)

/-- Simultaneous control of the two-endpoint marginal and degree variance. -/
theorem surplus_split (W : Host V) (s : Spine) (m : ℕ)
    (he : 2 ≤ size s) (hp : 0 < p W) :
    (p W ^ size s) ^ m * (fluct W s + p W ^ (2 * size s - 1) * variance W / 2) ≤
      surplus W s m := by
  have h := tree_gap W (treeOf s) (by rw [tree_edges]; exact he) hp
  have h₀ := tree_lower W (treeOf s)
  rw [tree_edges, ← size] at h h₀
  refine le_trans ?_ (moment_tangent W s m)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  rw [show 2 * size s - 1 = size s + (size s - 1) by omega, pow_add]
  linarith only [mul_le_mul_of_nonneg_left h (pow_pos hp (size s)).le,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (pow_pos hp (size s)).le)
      (sub_nonneg.mpr h₀)]

end
end Theta
