import Applications

/-! A tight example for the two entropy terms, with one isolated vertex.
The stationary walk puts all of its mass at the other vertex. -/

namespace Theta
open Real
noncomputable section

def spike : Host Bool where
  w x y := if x && y then 1 else 0
  symm x y := by cases x <;> cases y <;> rfl
  lo x y := by split <;> norm_num
  hi x y := by split <;> norm_num

theorem spike_entry (x y : Bool) : spike.w x y = if x && y then 1 else 0 := rfl

theorem spike_degree (x : Bool) : deg spike x = if x then 1 / 2 else 0 := by
  cases x <;> norm_num [deg, spike, avg, Fintype.sum_bool]

theorem spike_density : p spike = 1 / 4 := by
  rw [p, avg, Fintype.sum_bool]
  norm_num [spike_degree]

theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]

theorem spike_degree_kl : degKL spike = Real.log 2 := by
  rw [degKL, spike_density]
  norm_num [stat, avg, spike_degree, Fintype.sum_bool]
  simp only [one_div, log_inv, log_four]
  ring

theorem spike_chain (n : ℕ) (f : Bool → ℝ) :
    chain spike n f true = f true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, trans, spike_degree]
    norm_num [step, spike, avg, Fintype.sum_bool] at ih ⊢
    linarith only [ih]

theorem spike_joint_kl (s : Spine) : jointKL spike s = 2 * Real.log 2 := by
  classical
  norm_num [jointKL, joint, avg, Fintype.sum_bool, spike_degree,
    spike_density, spike_chain, pinWeight, log_four]
  ring

theorem spike_root (t : Tree) : root spike t true = (1 / 2 : ℝ) ^ edges t := by
  induction t with
  | point => simp [root, edges]
  | edge t ih =>
    rw [root, edges, pow_succ]
    norm_num [step, spike, avg, Fintype.sum_bool] at ih ⊢
    linarith only [ih]
  | fork t u ih jh => simp only [root, edges, ih, jh, pow_add]

theorem spike_kernel (s : Spine) (x y : Bool) :
    kernel spike s x y = if x && y then (1 / 2 : ℝ) ^ (size s - 1) else 0 := by
  induction s generalizing x with
  | link t u =>
    have he : size (.link t u) - 1 = edges t + edges u := by
      simp [size, len, extra]
    rw [kernel, he, pow_add]
    cases x <;> cases y <;> simp [spike_root, spike_entry]
  | extend t s ih =>
    have he : size (.extend t s) - 1 = edges t + ((size s - 1) + 1) := by
      have hp := len_pos s
      simp only [size, len, extra]
      omega
    rw [kernel, he, pow_add, pow_succ]
    simp only [avg, Fintype.sum_bool, ih]
    cases x <;> cases y <;> norm_num [spike_root, spike_entry]
    ring

theorem spike_moment (s : Spine) (m : ℕ) :
    moment spike s (m + 2) = ((1 / 2 : ℝ) ^ (size s - 1)) ^ (m + 2) / 4 := by
  norm_num [moment, avg, Fintype.sum_bool, spike_kernel, zero_pow]
  ring

theorem spike_gap (s : Spine) (m : ℕ) :
    logGap spike s m =
      ((m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) + 2 * (m + 1 : ℝ)) * Real.log 2 := by
  have hs : 1 ≤ size s := (len_pos s).trans (Nat.le_add_right _ _)
  rw [logGap, spike_density, spike_moment, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  simp only [log_pow, one_div, log_inv, log_four, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_sub hs, Nat.cast_one]
  ring

theorem spike_attains (s : Spine) (m : ℕ) :
    (m + 2 : ℝ) * ((size s - 1 : ℕ) : ℝ) * degKL spike +
      (m + 1 : ℝ) * jointKL spike s = logGap spike s m := by
  rw [spike_degree_kl, spike_joint_kl, spike_gap]
  ring

end
end Theta
