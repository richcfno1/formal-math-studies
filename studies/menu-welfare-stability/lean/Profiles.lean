import Prescribed

/-!
# Inverting the score profile

An arbitrary real sequence of desired left limits, anchored at zero,
determines a sequence of signed weights. Its first n entries can be
used to perturb a strictly positive optimizer.
-/

open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

def running (b : ℝ) (r y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => running b r y k +
      (r k * y (k+1) - y k - b * (r k - 1) * running b r y k) / factor b (r k)

def response (b : ℝ) (r y : ℕ → ℝ) (k : ℕ) :=
  running b r y (k+1) - running b r y k

theorem response_mass (b : ℝ) (r y : ℕ → ℝ) (k : ℕ) :
    mass (response b r y) k = running b r y k := by
  induction k with
  | zero => simp [mass,running]
  | succ k ih =>
    rw [mass_step,ih,response]
    ring

theorem response_side (hb : Mix b) (hr : Ladder r) {y : ℕ → ℝ} (hy : y 0 = 0) (k : ℕ) :
    side b r (response b r y) k = y k := by
  induction k with
  | zero => rw [side_zero,hy]
  | succ k ih =>
    apply mul_left_cancel₀ (ratio_pos hr k).ne'
    rw [side_step hr, ih, response_mass]
    have hd := zero_lt_one.trans (factor_gt hb (hr k))
    rw [response, running, add_sub_cancel_left, mul_div_cancel₀ _ hd.ne']
    ring

def shift (w z : ℕ → ℝ) (δ : ℝ) (i : ℕ) := w i + δ*z i

theorem shift_mass (w z : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    mass (shift w z δ) k = mass w k + δ*mass z k := by
  simp [mass,shift,sum_add_distrib,mul_sum]

theorem shift_payment (r w z : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    payment r (shift w z δ) k = payment r w k + δ*payment r z k := by
  simp [payment,shift, add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem shift_side (b : ℝ) (r w z : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    side b r (shift w z δ) k = side b r w k + δ*side b r z k := by
  unfold side
  rw [shift_mass,shift_payment]
  ring

open Filter
open scoped Topology

theorem shift_pos (n : ℕ) (z : ℕ → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i < n, 0 < shift w z δ i := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ h => by omega
  | succ n ih =>
    have h : Continuous (fun δ => shift w z δ n) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hp : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < shift w z δ n :=
      h.continuousAt.eventually (lt_mem_nhds (by simpa [shift] using hw n))
    filter_upwards [ih,hp] with δ h₁ h₂ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact h₁ i hi
    exact h₂

def coeff (b : ℝ) (r : ℕ → ℝ) (k : ℕ) :=
  (1-b)*b*scale b r k*(r k - 1)

theorem prefix_defect (hr : Ladder r) (b R : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    b*scale b r k*mass w k = (scale b r k-(1-b))*R + leakage k b r w R := by
  unfold leakage
  linear_combination -ledger hr w b R k

end Menu
