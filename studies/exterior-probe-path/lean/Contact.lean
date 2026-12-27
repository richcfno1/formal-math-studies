import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The alternating witness and interpolation identities. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}

def Design (D : Finset ℝ) (x : Fin d → ℝ) := StrictMono x ∧ ∀ i, x i ∈ D

def ExteriorTo (D : Finset ℝ) (z : ℝ) := ∀ a ∈ D, a < z

def signs (i : Fin d) : ℝ := (-1)^(d - 1 - i.val)

def weight (x : Fin d → ℝ) (i : Fin d) (z : ℝ) : ℝ :=
  eval z (Lagrange.basis univ x i)

def factor (x : Fin d → ℝ) (z : ℝ) := ∏ i, (z - x i)

def predict (x : Fin d → ℝ) (f : ℝ → ℝ) (z : ℝ) := ∑ i, f (x i) * weight x i z

def contact (h : ℝ → ℝ) (A : ℝ) (x : Fin d → ℝ) : ℝ[X] :=
  C A * nodal univ x + interpolate univ x (fun i => signs i * h (x i))

def radius (h : ℝ → ℝ) (A : ℝ) (x : Fin d → ℝ) (z : ℝ) :=
  A * factor x z + ∑ i, h (x i) * |weight x i z|

def Optimal (D : Finset ℝ) (h : ℝ → ℝ) (A z : ℝ) (x : Fin d → ℝ) :=
  Design D x ∧ ∀ y : Fin d → ℝ, Design D y → radius h A x z ≤ radius h A y z

theorem factor_pos (hz : ∀ i, x i < z) : 0 < factor x z :=
  prod_pos fun i _ => sub_pos.mpr (hz i)

theorem signs_unit (i : Fin d) : |signs i| = 1 := by simp [signs]

theorem signs_sq (i : Fin d) : signs i * signs i = 1 := by
  rw [signs,← mul_pow]
  simp

theorem weight_sign (hx : StrictMono x) (hz : ∀ i, x i < z) (i : Fin d) :
    0 < signs i * weight x i z := by
  have he : signs i = ∏ j ∈ univ.erase i, (if i < j then (-1 : ℝ) else 1) := by
    rw [← prod_filter]
    have hg : ((univ.erase i).filter (fun j => i < j)) = Ioi i := by
      ext j
      simp [and_iff_right_of_imp (show i < j → j ≠ i from fun h => h.ne')]
    rw [hg,prod_const,Fin.card_Ioi,signs]
  rw [he,weight,Lagrange.basis,eval_prod,← prod_mul_distrib]
  apply prod_pos
  intro j hj
  rw [basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,← mul_assoc]
  refine mul_pos ?_ (sub_pos.mpr (hz j))
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hj | hj
  · rw [ite_eq_right hj.not_gt,one_mul]
    exact inv_pos.mpr (sub_pos.mpr (hx hj))
  · rw [ite_eq_left hj,neg_one_mul]
    exact neg_pos.mpr (inv_lt_zero.mpr (sub_neg.mpr (hx hj)))

theorem signed_weight (hx : StrictMono x) (hz : ∀ i, x i < z) (i : Fin d) :
    signs i * weight x i z = |weight x i z| := by
  conv_lhs => rw [← abs_of_pos (weight_sign hx hz i),abs_mul,signs_unit,one_mul]

theorem contact_node (h : ℝ → ℝ) (A : ℝ) (hx : StrictMono x) (i : Fin d) :
    eval (x i) (contact h A x) = signs i * h (x i) := by
  rw [contact,eval_add,eval_mul,eval_nodal_at_node (mem_univ i),mul_zero,zero_add]
  exact eval_interpolate_at_node _ hx.injective.injOn (mem_univ i)

theorem contact_radius (h : ℝ → ℝ) (A : ℝ) (hx : StrictMono x) (hz : ∀ i, x i < z) :
    eval z (contact h A x) = radius h A x z := by
  rw [contact,eval_add,eval_mul,eval_C,eval_nodal,interpolate_apply,eval_finsetSum,radius,factor]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,← signed_weight hx hz i,weight]
  ring

theorem contact_change (h : ℝ → ℝ) (A : ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    contact h A x = C A * nodal univ y +
      interpolate univ y (fun i => eval (y i) (contact h A x)) := by
  let p := contact h A x - C A * nodal univ y
  have hn : (nodal univ x - nodal univ y).degree < ↑(univ : Finset (Fin d)).card := by
    have h₀ := degree_sub_lt_left ((degree_nodal (s := univ) (v := x)).trans
        (degree_nodal (s := univ) (v := y)).symm)
      nodal_ne_zero (nodal_monic.leadingCoeff.trans nodal_monic.leadingCoeff.symm)
    rwa [degree_nodal] at h₀
  have hp : p.degree < ↑(univ : Finset (Fin d)).card := by
    have h₁ : p = C A * (nodal univ x - nodal univ y) +
        interpolate univ x (fun i => signs i * h (x i)) := by
      unfold p contact
      ring
    rw [h₁]
    apply (degree_add_le _ _).trans_lt
    refine max_lt ?_ (degree_interpolate_lt _ hx.injective.injOn)
    by_cases ha : A = 0
    · simp [ha]
    · rwa [degree_C_mul ha]
  have eq := eq_interpolate (v := y) hy.injective.injOn hp
  have hv (i : Fin d) : eval (y i) p = eval (y i) (contact h A x) := by
    unfold p
    rw [eval_sub,eval_mul,eval_nodal_at_node (mem_univ i),mul_zero,sub_zero]
  simp only [hv] at eq
  rw [← eq]
  unfold p
  ring

theorem contact_at (h : ℝ → ℝ) (A : ℝ) (hx : StrictMono x) (hy : StrictMono y) (z : ℝ) :
    eval z (contact h A x) = A * factor y z + predict y (fun a => eval a (contact h A x)) z := by
  conv_lhs => rw [contact_change h A hx hy,eval_add,eval_mul,eval_C,eval_nodal,
    interpolate_apply,eval_finsetSum]
  simp only [factor,predict,weight,eval_mul,eval_C]

end Exterior
