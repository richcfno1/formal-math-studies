import RangeContinuity
import Comparison
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A mixed cardinal test gives an exact displacement identity.
Letting the two rules coalesce recovers a path derivative from raw moments. -/

noncomputable section
namespace Prony
open Finset Filter Topology

variable {n : ℕ} {L U : ℝ} {m p : ℕ → ℝ} {x a y b : Fin n → ℝ}

/-- Coefficient vector of the unnormalized polynomial
`∏ j ≠ i, (x j - t)` in the variable `t`. -/
def pivotVector (x : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  synth x (Pi.single i 1)

theorem pivot_eval (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    value (pivotVector x i) t = (cardPoly x i).eval (-t) := by
  rw [pivotVector, value_synth, sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_mul]
  · simp

theorem pivot_zero (x : Fin n → ℝ) {i j : Fin n} (hji : j ≠ i) :
    value (pivotVector x i) (x j) = 0 := by
  rw [pivotVector, value_pivot, Pi.single_eq_of_ne hji, zero_mul]

def mixed (m : ℕ → ℝ) (v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * w j * m (i.val + j.val)

theorem mixed_eval (h : Gram m x a) (v w : Fin n → ℝ) :
    mixed m v w = ∑ k, a k * (value v (x k) * value w (x k)) := by
  unfold mixed
  unfold Gram at h
  simp_rw [h, mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [value, value, sum_mul_sum]
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- The denominator in the two-rule sensitivity formula.
Its nonvanishing is needed only for division. -/
def crossMass (x y b : Fin n → ℝ) (i : Fin n) : ℝ :=
  b i * (value (pivotVector x i) (y i) * value (pivotVector y i) (y i))

/-- Exact displacement without any division or separation between rules. -/
theorem node_displacement (hx : Rule L U m x a) (hy : Rule L U p y b) (i : Fin n) :
    mixed (lower (x i) (fun k => p k - m k)) (pivotVector x i) (pivotVector y i) =
      (y i - x i) * crossMass x y b i := by
  have hlin (v w : Fin n → ℝ) :
      mixed (lower (x i) (fun k => p k - m k)) v w =
        mixed (lower (x i) p) v w - mixed (lower (x i) m) v w := by
    simp only [mixed, lower, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    ring
  rw [hlin, mixed_eval (lower_gram_exact _ hy.exactness),
    mixed_eval (lower_gram_exact _ hx.exactness), ← sum_sub_distrib, sum_eq_single i]
  · unfold crossMass
    ring
  · intro j _ hji
    rw [pivot_zero y hji, pivot_zero x hji]
    ring
  · simp

theorem crossMass_pos (hx : Rule L U m x a) (i : Fin n) : 0 < crossMass x x a i := by
  rw [crossMass, ← sq, pivot_eval]
  exact mul_pos (hx.mass i) (sq_pos_of_ne_zero (cardPoly_ne hx.mono.injective i))

open Polynomial in
theorem continuous_card_coeff (s : Finset (Fin n)) (k : ℕ) :
    Continuous (fun x : Fin n → ℝ => (∏ j ∈ s, (X + C (x j))).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [prod_insert hi, add_mul, coeff_add, coeff_C_mul]
    cases k with
    | zero =>
      simp only [coeff_X_mul_zero, zero_add]
      exact (continuous_apply i).mul (ih 0)
    | succ k =>
      simp only [coeff_X_mul]
      exact (ih k).add ((continuous_apply i).mul (ih (k+1)))

theorem continuous_pivot (i : Fin n) : Continuous (fun x : Fin n → ℝ => pivotVector x i) := by
  apply continuous_pi
  intro j
  have he (x : Fin n → ℝ) : pivotVector x i j = (cardPoly x i).coeff j.val * (-1 : ℝ)^j.val := by
    change ∑ k, (Pi.single i 1 : Fin n → ℝ) k * (cardPoly x k).coeff j.val * (-1 : ℝ)^j.val = _
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro k _ hki
      rw [Pi.single_eq_of_ne hki, zero_mul, zero_mul]
    · simp
  simp_rw [he]
  exact (continuous_card_coeff _ _).mul continuous_const

theorem unique_nodes (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U m y b) : x = y := by
  funext i
  exact le_antisymm (node_le hL hx hy (fun _ _ => le_rfl) i)
    (node_le hL hy hx (fun _ _ => le_rfl) i)

theorem continuous_crossMass (x : Fin n → ℝ) (i : Fin n) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => crossMass x z.1 z.2 i) := by
  have hc := continuous_pivot i
  unfold crossMass value
  fun_prop

theorem secant_test (hx : Rule L U m x a) (hy : Rule L U p y b) (i : Fin n) (d : ℝ) :
    mixed (lower (x i) (fun k => (p k - m k) / d)) (pivotVector x i) (pivotVector y i) =
      (y i - x i) / d * crossMass x y b i := by
  rw [div_mul_eq_mul_div, ← node_displacement hx hy, div_eq_mul_inv]
  simp only [mixed, lower, sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [div_eq_mul_inv]
  ring

variable {S : Set ℝ} {M : ℝ → ℕ → ℝ} {D : ℕ → ℝ} {t : ℝ}
  {X A : ℝ → Fin n → ℝ}

theorem tendsto_secant_test (i : Fin n)
    (hd : ∀ k, k < 2*n → HasDerivWithinAt (fun s => M s k) (D k) S t)
    (hc : ContinuousWithinAt X S t) :
    Tendsto (fun s =>
        mixed (lower (X t i) (fun k => (M s k - M t k)/(s-t)))
          (pivotVector (X t) i) (pivotVector (X s) i))
      (𝓝[S \ {t}] t)
      (𝓝 (form (lower (X t i) D) (pivotVector (X t) i))) := by
  have hs (k : ℕ) (hk : k < 2*n) :
      Tendsto (fun s => (M s k - M t k)/(s-t)) (𝓝[S \ {t}] t) (𝓝 (D k)) := by
    simpa only [slope_fun_def_field] using (hasDerivWithinAt_iff_tendsto_slope.mp (hd k hk))
  have hv (j : Fin n) :
      Tendsto (fun s => pivotVector (X s) i j) (𝓝[S \ {t}] t) (𝓝 (pivotVector (X t) i j)) :=
    (((continuous_apply j).comp (continuous_pivot i)).tendsto _).comp
      (hc.mono Set.sdiff_subset).tendsto
  unfold mixed form lower
  refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_const_nhds.mul (hv j)).mul
    ((hs _ (by omega)).sub (tendsto_const_nhds.mul (hs _ (by omega))))

/-- The path derivative needs no assumed regularity of the unknown nodes or
weights. It allows one-sided derivatives at the boundary of a moment segment. -/
theorem node_derivative (hL : 0 ≤ L) (ht : t ∈ S)
    (h : ∀ s ∈ S, Rule L U (M s) (X s) (A s))
    (hc : ∀ k, k < 2*n → ContinuousOn (fun s => M s k) S)
    (hd : ∀ k, k < 2*n → HasDerivWithinAt (fun s => M s k) (D k) S t)
    (i : Fin n) :
    HasDerivWithinAt (fun s => X s i)
      (form (lower (X t i) D) (pivotVector (X t) i) / crossMass (X t) (X t) (A t) i) S t := by
  have hX : ContinuousOn X S ∧ ContinuousOn A S := by
    rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
    exact continuous_rule (M := fun s : S => M s) (Nat.zero_lt_of_lt i.isLt)
      (fun _ _ _ _ _ => unique_nodes hL)
      (fun k hk => continuousOn_iff_continuous_domRestrict.mp (hc k hk))
      (fun s => h s s.property)
  have hmass : Tendsto (fun s => crossMass (X t) (X s) (A s) i)
      (𝓝[S \ {t}] t) (𝓝 (crossMass (X t) (X t) (A t) i)) :=
    by
      have hXT := ((hX.1 t ht).mono (Set.sdiff_subset (s := S) (t := {t}))).tendsto
      have hAT := ((hX.2 t ht).mono (Set.sdiff_subset (s := S) (t := {t}))).tendsto
      have hh := ((continuous_crossMass (X t) i).tendsto (X t, A t)).comp (hXT.prodMk_nhds hAT)
      exact hh
  have hne := (crossMass_pos (h t ht) i).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply ((tendsto_secant_test i hd (hX.1 t ht)).div hmass hne).congr'
  filter_upwards [eventually_mem_nhdsWithin, hmass.eventually_ne hne] with s hs hcs
  rw [Pi.div_apply, secant_test (h t ht) (h s hs.1), mul_div_cancel_right₀ _ hcs,
    slope_def_field]

end Prony
