import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Roots

/-! Inverse sum indeg energy and a criterion for computing it exactly from
a full orthogonal eigenbasis. -/
namespace ISI
open Finset Matrix
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def value (A : Matrix V V ℝ) := (A.charpoly.roots.map (fun x => |x|)).sum
def dot (f g : V → ℝ) := ∑ i, f i*g i
def Eigen (A : Matrix V V ℝ) (v : V → ℝ) (t : ℝ) :=
  ∀ x, (∑ y, A x y * v y) = v x*t

omit [DecidableEq V] in
theorem unequal {A : Matrix V V ℝ} (s : ∀ i j, A i j = A j i)
    {u v : V → ℝ} {a b : ℝ} (p : Eigen A u a) (q : Eigen A v b) (ne : a ≠ b) :
    dot u v = 0 := by
  have h : dot u v * a = dot u v * b := by
    calc
      _ = ∑ x, ∑ y, A x y * u y * v x := by
        rw [dot,sum_mul]
        apply sum_congr rfl
        intro x _
        rw [← sum_mul,p]; ring
      _ = _ := by
        rw [sum_comm,dot,sum_mul]
        apply sum_congr rfl
        intro y _
        rw [mul_assoc,← q,mul_sum]
        apply sum_congr rfl
        intro x _
        rw [s x y]; ring
  exact (mul_eq_zero.mp (show dot u v*(a-b) = 0 by rw [mul_sub,h,sub_self])).resolve_right
    (sub_ne_zero.mpr ne)

omit [DecidableEq V] in
theorem positive {u : V → ℝ} (p : ∃ i, u i ≠ 0) : 0 < dot u u := by
  obtain ⟨i,h⟩ := p
  exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr h⟩

theorem diagonal_value (d : V → ℝ) :
    (diagonal d).charpoly.roots.card = Fintype.card V ∧ value (diagonal d) = ∑ i, |d i| := by
  have eq : (diagonal d).charpoly.roots = (univ : Finset V).val.map d := by
    rw [charpoly_diagonal]
    have t := Polynomial.roots_multiset_prod_X_sub_C ((univ : Finset V).val.map d)
    rw [Multiset.map_map] at t
    exact t
  exact ⟨by simp [eq],by rw [value,eq,Multiset.map_map]; rfl⟩

theorem basis_value (A : Matrix V V ℝ) (u : V → V → ℝ) (d : V → ℝ)
    (ev : ∀ i, Eigen A (u i) (d i))
    (nz : ∀ i, ∃ x, u i x ≠ 0)
    (ort : ∀ i j, i ≠ j → dot (u i) (u j) = 0) :
    A.charpoly.roots.card = Fintype.card V ∧ value A = ∑ i, |d i| := by
  let P : Matrix V V ℝ := Matrix.of (fun x i => u i x)
  let Q : Matrix V V ℝ := Matrix.of (fun i x => u i x / dot (u i) (u i))
  have inv : Q*P = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ x, u i x / dot (u i) (u i) * u j x) = _
    simp_rw [div_mul_eq_mul_div,div_eq_mul_inv,← sum_mul]
    change dot (u i) (u j) * _ = _
    by_cases e : i=j
    · subst j; simp [(positive (nz i)).ne']
    · simp [e,ort i j e]
  have conj : A*P = P*diagonal d := by
    ext x j
    rw [Matrix.mul_apply,mul_diagonal]
    exact ev j x
  unfold value
  rw [charpoly_eq_of_mul_eq_mul (det_ne_zero_of_left_inverse inv) conj]
  exact diagonal_value d

end
end ISI
