import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A source held at potential 1, a grounded terminal, and a finite set of
labelled taps. Existence, uniqueness, comparison and reciprocity are derived
directly from the nodal equations.
-/

namespace Shunt
open Finset
noncomputable section

@[ext]
structure Net (V : Type) where
  feed : V → ℝ
  leak : V → ℝ
  edge : V → V → ℝ
  bypass : ℝ
  feed_pos : ∀ i, 0 < feed i
  leak_nn : ∀ i, 0 ≤ leak i
  edge_nn : ∀ i j, 0 ≤ edge i j
  symm : ∀ i j, edge i j = edge j i
  diag : ∀ i, edge i i = 0
  bypass_nn : 0 ≤ bypass

variable {V : Type} [Fintype V] (A : Net V) {g h : V → ℝ}

/-- The loaded nodal admittance applied to a vector. -/
def nodal (g : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := (A.feed i + A.leak i + g i) * x i + ∑ j, A.edge i j * (x i - x j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, add_sub_add_comm, sum_add_distrib]
    ring
  map_smul' r x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    rw [mul_left_comm]
    congr 1
    exact sum_congr rfl fun j _ => by ring

theorem nodal_apply (g x : V → ℝ) (i : V) :
    nodal A g x i = (A.feed i + A.leak i + g i) * x i +
      ∑ j, A.edge i j * (x i - x j) := rfl

theorem maximum_principle (hg : ∀ i, 0 ≤ g i) (x : V → ℝ)
    (hx : ∀ i, 0 ≤ nodal A g x i) (i : V) : 0 ≤ x i := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ x ⟨i,mem_univ _⟩
  refine le_trans ?_ (hj i (mem_univ _))
  have h1 : ∑ k, A.edge j k * (x j - x k) ≤ 0 :=
    sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (A.edge_nn _ _)
      (sub_nonpos.mpr (hj k hk))
  have h2 : 0 < A.feed j + A.leak j + g j :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (A.feed_pos j) (A.leak_nn j)) (hg j)
  have h3 := hx j
  rw [nodal_apply] at h3
  by_contra! h
  linarith [mul_neg_of_pos_of_neg h2 h]

theorem nodal_injective (hg : ∀ i, 0 ≤ g i) : Function.Injective (nodal A g) := by
  intro x y h
  funext i
  have a := maximum_principle A hg (x-y) (by simp [h]) i
  have b := maximum_principle A hg (y-x) (by simp [h]) i
  simp only [Pi.sub_apply] at a b
  linarith

theorem nodal_surjective (hg : ∀ i, 0 ≤ g i) : Function.Surjective (nodal A g) :=
  LinearMap.injective_iff_surjective.mp (nodal_injective A hg)

/-- Outside the passive range the auxiliary solver is assigned zero. -/
def solve (g x : V → ℝ) : V → ℝ := by
  classical
  exact if hg : ∀ i, 0 ≤ g i then (nodal_surjective A hg x).choose else 0

theorem solve_spec (hg : ∀ i, 0 ≤ g i) (x : V → ℝ) :
    nodal A g (solve A g x) = x := by
  unfold solve
  rw [dite_eq_left hg]
  exact (nodal_surjective A hg x).choose_spec

def voltage (g : V → ℝ) := solve A g A.feed

def response (g : V → ℝ) := A.bypass + ∑ i, A.feed i * (1 - voltage A g i)

theorem volt_eq (hg : ∀ i, 0 ≤ g i) : nodal A g (voltage A g) = A.feed :=
  solve_spec A hg _

theorem volt_bounds (hg : ∀ i, 0 ≤ g i) (i : V) :
    0 < voltage A g i ∧ voltage A g i ≤ 1 := by
  have nn := maximum_principle A hg (voltage A g) (by
    rw [volt_eq A hg]
    exact fun j => (A.feed_pos j).le)
  constructor
  · apply lt_of_le_of_ne (nn i)
    intro hi
    have h := congrFun (volt_eq A hg) i
    rw [nodal_apply, ← hi, mul_zero, zero_add] at h
    apply (A.feed_pos i).not_ge
    rw [← h]
    exact sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (A.edge_nn _ _) (sub_nonpos.mpr (nn j))
  · have h := maximum_principle A hg ((fun _ => 1) - voltage A g) (by
      rw [map_sub, volt_eq A hg]
      intro j
      simp [nodal_apply]
      linarith [A.leak_nn j, hg j]) i
    exact sub_nonneg.mp h

theorem reciprocity (g x y : V → ℝ) :
    ∑ i, x i * nodal A g y i = ∑ i, y i * nodal A g x i := by
  have h : (∑ i, ∑ j, x i * (A.edge i j * y j)) =
      ∑ i, ∑ j, y i * (A.edge i j * x j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [A.symm j i]; ring
  simp only [nodal_apply, mul_sub, sum_sub_distrib, mul_add, mul_sum, sum_add_distrib, h]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem response_diff (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) :
    response A g - response A h = ∑ i, (g i - h i) * voltage A g i * voltage A h i := by
  have hd (i : V) :
      nodal A g (voltage A h) i = A.feed i + (g i - h i) * voltage A h i := by
    have := congrFun (volt_eq A hh) i
    rw [nodal_apply] at this ⊢
    linarith
  have he := reciprocity A g (voltage A g) (voltage A h)
  rw [volt_eq A hg] at he
  simp_rw [hd, mul_add, sum_add_distrib] at he
  unfold response
  have hmul (x : V → ℝ) : (∑ i, A.feed i * x i) = ∑ i, x i * A.feed i :=
    sum_congr rfl fun i _ => mul_comm _ _
  have hp : (∑ i, (g i - h i) * voltage A g i * voltage A h i) =
      ∑ i, voltage A g i * ((g i - h i) * voltage A h i) :=
    sum_congr rfl fun i _ => by ring
  rw [hp]
  simp only [mul_sub, sum_sub_distrib, hmul]
  linarith

end
end Shunt
