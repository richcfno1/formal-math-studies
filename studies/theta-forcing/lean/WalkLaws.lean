import Markov

/-! Linearity, positivity and stationarity for the degree-biased walk. -/

namespace Theta

variable {V : Type} [Fintype V]

theorem stat_add (W : Host V) (f g : V → ℝ) :
    stat W (fun x => f x + g x) = stat W f + stat W g := by
  simp only [stat, mul_add, avg_add]

theorem stat_sub (W : Host V) (f g : V → ℝ) :
    stat W (fun x => f x - g x) = stat W f - stat W g := by
  simp only [stat, mul_sub, avg_sub]

theorem stat_mul (W : Host V) (a : ℝ) (f : V → ℝ) :
    stat W (fun x => a * f x) = a * stat W f := by
  simp only [stat, mul_left_comm (deg W _) a, avg_mul]

theorem stat_const (W : Host V) (a : ℝ) : stat W (fun _ => a) = p W * a :=
  avg_mul_right (deg W) a

theorem stat_mono (W : Host V) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) :
    stat W f ≤ stat W g :=
  avg_mono fun x => mul_le_mul_of_nonneg_left (h x) (deg_lo W x)

theorem trans_add (W : Host V) (f g : V → ℝ) :
    trans W (fun x => f x + g x) = fun x => trans W f x + trans W g x := by
  funext x
  unfold trans
  split
  · rfl
  simp only [step, mul_add, avg_add, add_div]

theorem trans_sub (W : Host V) (f g : V → ℝ) :
    trans W (fun x => f x - g x) = fun x => trans W f x - trans W g x := by
  funext x
  unfold trans
  split
  · rfl
  simp only [step, mul_sub, avg_sub, sub_div]

theorem trans_const (W : Host V) (a : ℝ) : trans W (fun _ => a) = fun _ => a := by
  funext x
  unfold trans
  split
  · rfl
  next h =>
    rw [step, avg_mul_right]
    exact mul_div_cancel_left₀ _ h

theorem trans_mul (W : Host V) (a : ℝ) (f : V → ℝ) :
    trans W (fun x => a * f x) = fun x => a * trans W f x := by
  funext x
  unfold trans
  split
  · rfl
  simp only [step, mul_left_comm (W.w x _) a, avg_mul, mul_div_assoc]

theorem trans_mono (W : Host V) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) :
    trans W f x ≤ trans W g x := by
  unfold trans
  split
  · exact h x
  exact div_le_div_of_nonneg_right
    (avg_mono fun y => mul_le_mul_of_nonneg_left (h y) (W.lo x y)) (deg_lo W x)

theorem chain_const (W : Host V) (n : ℕ) (a : ℝ) : chain W n (fun _ => a) = fun _ => a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih, trans_const]

theorem chain_add (W : Host V) (n : ℕ) (f g : V → ℝ) :
    chain W n (fun x => f x + g x) = fun x => chain W n f x + chain W n g x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain, ih, trans_add]

theorem chain_mul (W : Host V) (n : ℕ) (a : ℝ) (f : V → ℝ) :
    chain W n (fun x => a * f x) = fun x => a * chain W n f x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain, ih, trans_mul]

theorem chain_mono (W : Host V) (n : ℕ) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) :
    chain W n f x ≤ chain W n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact trans_mono W ih x

/-- At an isolated vertex the entire row vanishes. -/
theorem deg_trans (W : Host V) (f : V → ℝ) (x : V) :
    deg W x * trans W f x = step W f x := by
  unfold trans
  split
  next hd =>
    let : Nonempty V := ⟨x⟩
    have hz : ∀ y, W.w x y = 0 := fun y =>
      le_antisymm (le_of_not_gt fun hy => hd.le.not_gt
        (avg_pos_at (W.lo x) (x := y) hy)) (W.lo x y)
    simp only [step, hz, zero_mul, avg_const, hd]
  next hd => exact mul_div_cancel₀ _ hd

theorem stat_trans (W : Host V) (f : V → ℝ) : stat W (trans W f) = stat W f := by
  unfold stat
  simp only [deg_trans, avg_step_deg]

theorem stat_chain (W : Host V) (n : ℕ) (f : V → ℝ) :
    stat W (chain W n f) = stat W f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, stat_trans, ih]

end Theta
