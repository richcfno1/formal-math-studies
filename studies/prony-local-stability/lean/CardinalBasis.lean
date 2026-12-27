import MomentDefs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Prony
open Finset Polynomial

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

/-- Evaluating a coefficient vector of length n. -/
def value (v : Fin n → ℝ) (t : ℝ) : ℝ := ∑ j, v j * t ^ j.val

/-- Using plus signs keeps all coefficients nonnegative on the positive axis. -/
def cardPoly (x : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (X + C (x j))

theorem cardPoly_degree (x : Fin n → ℝ) (i : Fin n) : (cardPoly x i).natDegree < n := by
  apply lt_of_le_of_lt (natDegree_prod_le _ _)
  simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by decide)

theorem plus_coeff_nonneg (hx : ∀ i, 0 ≤ x i) (s : Finset (Fin n)) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C (x i))).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty, coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    rw [prod_insert hi, add_mul, coeff_add, coeff_C_mul]
    refine add_nonneg ?_ (mul_nonneg (hx i) (ih k))
    cases k with
    | zero => rw [coeff_X_mul_zero]
    | succ k => rw [coeff_X_mul]; exact ih k

theorem cardPoly_ne (hx : Function.Injective x) (i : Fin n) :
    (cardPoly x i).eval (-x i) ≠ 0 := by
  rw [cardPoly, eval_prod, prod_ne_zero_iff]
  intro j hj
  rw [eval_add, eval_X, eval_C, neg_add_eq_sub]
  exact sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1)

/-- Expansion in the unnormalized cardinal polynomials evaluated at minus the variable. -/
def synth (x : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun c j := ∑ i, c i * (cardPoly x i).coeff j.val * (-1 : ℝ)^j.val
  map_add' c d := by ext; simp [add_mul, sum_add_distrib]
  map_smul' r c := by ext; simp [mul_assoc, mul_sum]

theorem value_synth (x c : Fin n → ℝ) (t : ℝ) :
    value (synth x c) t = ∑ i, c i * (cardPoly x i).eval (-t) := by
  simp only [value, synth, LinearMap.coe_mk, AddHom.coe_mk, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (cardPoly_degree x i), ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← neg_one_mul t, mul_pow]
  ring

theorem value_pivot (c : Fin n → ℝ) (i : Fin n) :
    value (synth x c) (x i) = c i * (cardPoly x i).eval (-x i) := by
  rw [value_synth, sum_eq_single i]
  · intro j _ hji
    rw [cardPoly, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩)]
    · simp
    · simp
  · simp

theorem synth_injective (hx : Function.Injective x) : Function.Injective (synth x) := by
  intro c d he
  funext i
  apply mul_right_cancel₀ (cardPoly_ne hx i)
  rw [← value_pivot, ← value_pivot, he]

theorem synth_surjective (hx : Function.Injective x) : Function.Surjective (synth x) :=
  LinearMap.surjective_of_injective (synth_injective hx)

theorem synth_majorant (hx : ∀ i, 0 ≤ x i) (c : Fin n → ℝ) (j : Fin n) :
    |synth x c j| ≤ (-1 : ℝ)^j.val * synth x (fun i => |c i|) j := by
  simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  have hn : 0 ≤ (cardPoly x i).coeff j.val := plus_coeff_nonneg hx _ _
  rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_pow, abs_neg, abs_one, one_pow]
  have ht : (-1 : ℝ)^j.val * (-1)^j.val = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc, mul_comm ((-1 : ℝ)^j.val), mul_assoc _ ((-1 : ℝ)^j.val), ht]

end Prony
