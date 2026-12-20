import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

def factors (n : ℕ) (u : ℕ → ℝ) : ℝ[X] :=
  ∏ i ∈ range n, (X - C (u i))

/-- Increasing roots indexed by 0,...,n−1 with an additional endpoint at zero. -/
structure Nodes (n : ℕ) (u : ℕ → ℝ) : Prop where
  inc : ∀ i j, i < j → j ≤ n → u i < u j
  top : u n = 0

structure Roots (n : ℕ) (p : ℝ[X]) (u : ℕ → ℝ)  : Prop extends Nodes n u where
  repr : ∃ c > 0, p = C c * factors n u

theorem Nodes.neg (h : Nodes n u) (hi : i < n) : u i < 0 :=
  h.top ▸ h.inc i n hi le_rfl

theorem Nodes.mono (h : Nodes n u) (hij : i ≤ j) (hj : j ≤ n) : u i ≤ u j := by
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (h.inc _ _ hl hj).le

theorem Nodes.ne (h : Nodes n u) (hi : i < n) (hj : j < n) (hne : i ≠ j) : u i ≠ u j := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (h.inc _ _ hl hj.le).ne
  exact (h.inc _ _ hl hi.le).ne'

theorem factors_degree (n : ℕ) (u : ℕ → ℝ) : (factors n u).natDegree = n := by
  rw [factors,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem Roots.degree (h : Roots n p u) : p.natDegree = n := by
  obtain ⟨c,hc,rfl⟩ := h.repr
  rw [natDegree_C_mul hc.ne',factors_degree]

theorem Roots.eval (h : Roots n p u) (hi : i < n) : Polynomial.eval (u i) p = 0 := by
  obtain ⟨c,_,rfl⟩ := h.repr
  rw [factors,eval_mul,eval_prod,prod_eq_zero (mem_range.mpr hi) (by simp),mul_zero]

theorem factors_zero (h : Nodes n u) : 0 < eval 0 (factors n u) := by
  rw [factors,eval_prod]
  exact prod_pos fun i hi => by simpa using h.neg (mem_range.mp hi)

theorem Roots.zero (h : Roots n p u) : 0 < Polynomial.eval 0 p := by
  obtain ⟨c,hc,rfl⟩ := h.repr
  rw [eval_mul,eval_C]
  exact mul_pos hc (factors_zero h.toNodes)

theorem Roots.nonzero (h : Roots n p u) : p ≠ 0 := by
  intro he
  simpa [he] using h.zero

theorem recover (h : Nodes n u) (hz : 0 < eval 0 p) (hd : p.natDegree ≤ n)
    (he : ∀ i < n, eval (u i) p = 0) : Roots n p u := by
  have hh : factors n u ∣ p := by
    refine prod_dvd_of_coprime ?_ fun i hi => dvd_iff_isRoot.mpr (he _ (mem_range.mp hi))
    intro i hi j hj hne
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (h.ne (mem_range.mp hi) (mem_range.mp hj) hne)))
  obtain ⟨q,rfl⟩ := hh
  have hn : factors n u * q ≠ 0 := by intro he';simp [he'] at hz
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),factors_degree] at hd
  have hq : q.natDegree = 0 := by omega
  refine ⟨h,q.coeff 0,?_,by rw [← eq_C_of_natDegree_eq_zero hq,mul_comm]⟩
  rw [eval_mul,eq_C_of_natDegree_eq_zero hq,eval_C] at hz
  exact pos_of_mul_pos_right hz (factors_zero h).le

theorem between (p : ℝ[X]) (h : x < y) (j : ℕ) (h₁ : (-1:ℝ)^j * eval x p < 0)
    (h₂ : 0 < (-1:ℝ)^j * eval y p) : ∃ t, x < t ∧ t < y ∧ eval t p = 0 := by
  have hc : Continuous (fun t => (-1:ℝ)^j * eval t p) := continuous_const.mul p.continuous
  obtain ⟨t,⟨hx,hy⟩,ht⟩ := intermediate_value_Ioo h.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h₁,h₂⟩)
  exact ⟨t,hx,hy,(mul_eq_zero.mp ht).resolve_left (by simp)⟩

end Lah
