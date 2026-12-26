import Sensitivity
import Radius
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Exact componentwise condition numbers for geometric absolute errors.
The extreme directions work simultaneously for every node. -/

noncomputable section
namespace Prony
open Finset Filter Topology

variable {n : ℕ} {L U t : ℝ} {m D : ℕ → ℝ} {x a : Fin n → ℝ}

/-- The node derivative as a function of the moment direction. -/
def velocity (x a : Fin n → ℝ) (D : ℕ → ℝ) (i : Fin n) : ℝ :=
  form (lower (x i) D) (pivotVector x i) / crossMass x x a i

/-- Coordinate sensitivity for the budget `|D k| ≤ t^k`. -/
def conditionNumber (x a : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (t + x i) * (outside x i t)^2 / a i

theorem pivot_sign (hx : ∀ i, 0 ≤ x i) (i j : Fin n) :
    |pivotVector x i j| = (-1 : ℝ)^j.val * pivotVector x i j := by
  have he : (fun k => |(Pi.single i 1 : Fin n → ℝ) k|) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply, apply_ite abs]
  have h := synth_majorant hx (Pi.single i 1) j
  rw [he] at h
  refine le_antisymm h ?_
  apply (le_abs_self _).trans
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem pivot_bound (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ k, k < 2*n → |D k| ≤ t^k) (i : Fin n) :
    |form (lower (x i) D) (pivotVector x i)| ≤
      (t + x i) * (value (pivotVector x i) (-t))^2 := by
  have hlocal (k : ℕ) (hk : k + 1 < 2*n) :
      |lower (x i) D k| ≤ (t + x i) * t^k := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (hx i)]
    refine (add_le_add (hd _ hk) (mul_le_mul_of_nonneg_left (hd k (by omega)) (hx i))).trans_eq ?_
    rw [pow_succ]
    ring
  unfold form
  rw [value, sq, sum_mul_sum]
  simp only [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (hlocal _ (by omega)) (abs_nonneg _)).trans_eq
  rw [abs_mul, pivot_sign hx, pivot_sign hx, pow_add, neg_pow, neg_pow]
  ring

theorem condition_bound (hL : 0 ≤ L) (hx : Rule L U m x a)
    (hd : ∀ k, k < 2*n → |D k| ≤ t^k) (i : Fin n) :
    |velocity x a D i| ≤ conditionNumber x a i t := by
  rw [velocity, abs_div, abs_of_pos (crossMass_pos hx i)]
  apply (div_le_div_of_nonneg_right
    (pivot_bound (t := t) (fun j => hL.trans (hx.left j).le) hd i) (crossMass_pos hx i).le).trans_eq
  rw [crossMass, pivot_eval, pivot_eval, neg_neg, conditionNumber, outside]
  have ha := (hx.mass i).ne'
  have hp := cardPoly_ne hx.mono.injective i
  field_simp

theorem geometric_velocity (hx : Rule L U m x a) (t r : ℝ) (i : Fin n) :
    velocity x a (fun k => r * (-t)^k) i = -r * conditionNumber x a i t := by
  have he (v : Fin n → ℝ) :
      form (lower (x i) (fun k => r * (-t)^k)) v =
        -r * (t + x i) * (value v (-t))^2 := by
    rw [form, value, sq, sum_mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [lower, pow_succ, pow_add]
    ring
  rw [velocity, he, crossMass, pivot_eval, pivot_eval, neg_neg, conditionNumber, outside]
  have ha := (hx.mass i).ne'
  have hp := cardPoly_ne hx.mono.injective i
  field_simp

/-- Both endpoints of the derivative interval are attained by single
directions, independent of the node index. -/
theorem condition_sharp (hx : Rule L U m x a) (ht : 0 ≤ t) :
    (∀ k : ℕ, |(-t)^k| ≤ t^k ∧ |(-((-t)^k))| ≤ t^k) ∧
    ∀ i, velocity x a (fun k => (-t)^k) i = -conditionNumber x a i t ∧
      velocity x a (fun k => -((-t)^k)) i = conditionNumber x a i t := by
  constructor
  · intro k
    simp [abs_pow, abs_of_nonneg ht]
  · intro i
    constructor
    · simpa using geometric_velocity hx t 1 i
    · simpa using geometric_velocity hx t (-1) i

/-- Every budgeted first-order direction is realized by a two-sided family
of exact rules. This applies in particular to both directions above. -/
theorem direction_path (hn : 0 < n) (hL : 0 ≤ L) (hx : Rule L U m x a)
    (ht : 0 ≤ t) (hd : ∀ k, k < 2*n → |D k| ≤ t^k) :
    ∃ X A : ℝ → Fin n → ℝ, X 0 = x ∧ A 0 = a ∧
      (∀ᶠ s in 𝓝 (0:ℝ), Rule L U (fun k => m k + s * D k) (X s) (A s)) ∧
      ∀ i, HasDerivAt (fun s => X s i) (velocity x a D i) 0 := by
  have hLU := lt_trans (hx.left ⟨0, hn⟩) (hx.right ⟨0, hn⟩)
  have small (r c : ℝ) : ∀ᶠ s in 𝓝 (0:ℝ), |s| * r * c < 1 := by
    have hc : Continuous (fun s : ℝ => |s| * r * c) := by fun_prop
    exact (hc.tendsto 0).eventually_lt_const (by simp)
  let M (s : ℝ) (k : ℕ) := m k + s * D k
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∃ u b : Fin n → ℝ, Rule L U (M s) u b := by
    filter_upwards [small (t+L) (kernel x (fun i => (x i - L) * a i) t),
      small (t+U) (kernel x (fun i => (U - x i) * a i) t)] with s hs hs'
    apply (exact_radius hn hL hLU hx (abs_nonneg s) ht).mpr ⟨hs, hs'⟩
    intro k hk
    simp only [M, budget, sub_add_cancel_left, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (hd k hk) (abs_nonneg s)
  obtain ⟨S, hS, hfit⟩ := eventually_iff_exists_mem.mp he
  have hsol (s : ℝ) : ∃ u b : Fin n → ℝ, s ∈ S → Rule L U (M s) u b := by
    by_cases hs : s ∈ S
    · obtain ⟨u, b, hu⟩ := hfit s hs
      exact ⟨u, b, fun _ => hu⟩
    · exact ⟨x, a, fun h => (hs h).elim⟩
  choose X A h using hsol
  have h₀ : Rule L U m (X 0) (A 0) := by simpa [M] using h 0 (mem_of_mem_nhds hS)
  have hx₀ := unique_nodes hL h₀ hx
  have ha₀ := masses_unique (show Rule L U m x (A 0) by rwa [hx₀] at h₀) hx
  refine ⟨X, A, hx₀, ha₀, eventually_iff_exists_mem.mpr ⟨S, hS, h⟩, ?_⟩
  have hc (k : ℕ) (_ : k < 2*n) : ContinuousOn (fun s => M s k) S := by
    unfold M
    fun_prop
  have hd' (k : ℕ) (_ : k < 2*n) : HasDerivWithinAt (fun s => M s k) (D k) S 0 := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (D k)).const_add (m k))
  intro i
  have hs := (node_derivative hL (mem_of_mem_nhds hS) h hc hd' i).hasDerivAt hS
  rw [hx₀, ha₀] at hs
  exact hs

end Prony
