import Principle

/-! A Stein identity for the binomial score including the two boundary parameters. -/

noncomputable section
namespace Ancillary

theorem score_derivative (n k : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    ∃ d, HasDerivAt (fun y => mean n y k f) d x ∧
      (1-x^2)*d = mean n x k (fun j => 2*(j : ℝ)*f j) -
        (2*k+n*(1+x))*mean n x k f := by
  induction n generalizing k with
  | zero =>
    exact ⟨0, hasDerivAt_const _ _, by simp [mean]⟩
  | succ n ih =>
    obtain ⟨d,hd,e⟩ := ih k
    obtain ⟨t,ht,g⟩ := ih (k+1)
    have a := (((hasDerivAt_id' x).const_sub 1).div_const 2).mul hd
    have b := (((hasDerivAt_id' x).const_add 1).div_const 2).mul ht
    refine ⟨_,a.add b,?_⟩
    simp only [mean]
    push_cast at *
    linear_combination (1-x)/2 * e + (1+x)/2 * g

def diff (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ := f j - shrink n a j

def bias (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  2/(n+a) * mean n x 0 (diff n a f)

def penalty (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  mean n x 0 (fun j => (diff n a f j)^2)

theorem bias_diff (n : ℕ) (a : ℝ) (f : ℕ → ℝ) : Differentiable ℝ (bias n a f) := by
  intro x
  obtain ⟨d,h,_⟩ := score_derivative n 0 (diff n a f) x
  exact (h.const_mul _).differentiableAt

theorem bias_score (n : ℕ) {a : ℝ} (ha : 0 < a) (f : ℕ → ℝ) (x : ℝ) :
    op a (bias n a f) x =
      mean n x 0 (fun j => 2*(shrink n a j - x)*diff n a f j) := by
  have p : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  obtain ⟨d,h,e⟩ := score_derivative n 0 (diff n a f) x
  have z : HasDerivAt (bias n a f) (2/(n+a)*d) x := h.const_mul _
  have b : (fun j => 2*(shrink n a j - x)*diff n a f j) =
      fun j : ℕ => 2/(n+a)*(2*(j : ℝ)*diff n a f j) +
        (-2/(n+a)*(n+(n+a)*x))*diff n a f j := by
    funext j
    unfold shrink line
    field_simp
    ring
  rw [op, z.deriv, bias, b, mean_add, mean_scale, mean_scale]
  push_cast at e
  field_simp
  linear_combination e

theorem risk_split (n : ℕ) {a : ℝ} (ha : 0 < a) (f : ℕ → ℝ) (x : ℝ) :
    risk n f x = cap (centre n a) (edge n a) x + penalty n a f x + op a (bias n a f) x := by
  rw [← shrink_risk n ha, bias_score n ha, risk, risk, penalty, ← mean_add, ← mean_add]
  apply mean_congr
  intro j _ _
  unfold diff
  ring

theorem penalty_nonneg (n : ℕ) (a : ℝ) (f : ℕ → ℝ) {x : ℝ} (l : -1 ≤ x) (u : x ≤ 1) :
    0 ≤ penalty n a f x := mean_nonneg l u (fun _ => sq_nonneg _)

theorem penalty_zero {n : ℕ} {a x : ℝ} {f : ℕ → ℝ} (l : -1 < x) (u : x < 1)
    (h : penalty n a f x = 0) (j : ℕ) (hj : j ≤ n) : f j = shrink n a j := by
  by_contra b
  have a' : 0 < (diff n a f j)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr b)
  have t : 0 < penalty n a f x := mean_pos l u (fun _ => sq_nonneg _) (Nat.zero_le j)
    (by omega) a'
  linarith

end Ancillary
