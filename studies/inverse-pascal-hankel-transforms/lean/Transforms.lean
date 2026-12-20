import Gram
import Tridiagonal
open Finset Polynomial
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

open Matrix

variable {U V Q : PowerSeries R} {a c b : R}

theorem diffForm (hq : ∀ i, PowerSeries.coeff i Q=PowerSeries.coeff i U-PowerSeries.coeff (i+1) U)
    (p : R[X]) : mu Q p = mu U p - mu U (X*p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add,map_add,hf,hg,map_add,map_add]
    ring
  | monomial i x =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,←pow_succ',scale,scale,scale,mono,mono,mono,hq]
    ring

theorem firstDet (h : Jacobi U V a c b)
    (hq : ∀ i, PowerSeries.coeff i Q=PowerSeries.coeff i U-PowerSeries.coeff (i+1) U) (n : ℕ) :
    (H Q n).det =
      b^(n.choose 2) * (tr (1-a) (1-c) (-1) (-b) (-b) n).det := by
  rw [gramDet Q (OP a c b) (bound _ _ _) (lead _ _ _)]
  have e : Gram Q (OP a c b) n = Matrix.of fun i j =>
      b^i.val * tr (1-a) (1-c) (-1) (-b) (-b) n i j := by
    ext i j
    simp only [Gram,tr,of_apply,diffForm hq,ortho h,xpair h,band]
    split_ifs <;> ring
  rw [e,det_mul_column (fun i : Fin n => b^i.val) _,wt]

def shifted (c b : R) : ℕ → R[X]
  | 0 => 1
  | i+1 => X * OP c c b i

theorem shiftBound (c b : R) (i : ℕ) : (shifted c b i).natDegree ≤ i := by
  cases i with
  | zero => simp [shifted]
  | succ i =>
    rw [shifted]
    exact (natDegree_mul_le_of_le natDegree_X_le (bound c c b i)).trans (by omega)

theorem shiftLead (c b : R) (i : ℕ) : (shifted c b i).coeff i=1 := by
  cases i with
  | zero => simp [shifted]
  | succ i => rw [shifted,coeff_X_mul,lead]

def scaleRow (x b : R) : ℕ → R
  | 0 => 1
  | i+1 => x*b^i

theorem shiftForm {x : R} (hq : ∀ i, PowerSeries.coeff (i+1) Q = x*PowerSeries.coeff i V)
    (p : R[X]) : mu Q (X*p) = x*mu V p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add,map_add,hf,hg,map_add,mul_add]
  | monomial i y =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,←pow_succ',scale,scale,mono,mono,hq]
    ring

theorem lone (h : Jacobi V V c c b) (j : ℕ) : mu V (OP c c b j) = if j=0 then 1 else 0 := by
  have e := ortho h j 0
  rw [show OP c c b 0=1 by rw [OP],mul_one] at e
  split <;> rename_i ht <;> simp [ht] at e ⊢
  all_goals exact e

theorem border {x : R} (h : Jacobi V V c c b)
    (hz : PowerSeries.coeff 0 Q=1) (hq : ∀ i, PowerSeries.coeff (i+1) Q=x*PowerSeries.coeff i V)
    (i j : ℕ) : mu Q (shifted c b i*shifted c b j) = scaleRow x b i * band 1 c 1 x b i j := by
  cases i <;> cases j
  · rw [shifted,mul_one,←pow_zero (X : R[X]),mono,hz]
    simp [scaleRow,band]
  · rw [shifted,shifted,one_mul,shiftForm hq,lone h]
    simp [scaleRow,band,eq_comm]
  · rw [shifted,shifted,mul_one,shiftForm hq,lone h]
    simp [scaleRow,band]
    split <;> simp_all
  · rename_i i j
    rw [shifted,shifted,show X * OP c c b i * (X * OP c c b j) =
       X*(X*(OP c c b i*OP c c b j)) by ring,shiftForm hq,xpair h]
    simp [band,scaleRow]
    ring

theorem secondDet {x : R} (h : Jacobi V V c c b)
    (hz : PowerSeries.coeff 0 Q=1) (hq : ∀ i, PowerSeries.coeff (i+1) Q=x*PowerSeries.coeff i V)
    (n : ℕ) : (H Q (n+1)).det = x^n*b^(n.choose 2)*(tr 1 c 1 x b (n+1)).det := by
  rw [gramDet Q (shifted c b) (shiftBound _ _) (shiftLead _ _)]
  have e : Gram Q (shifted c b) (n+1) = Matrix.of fun i j =>
      scaleRow x b i.val * tr 1 c 1 x b (n+1) i j := by
    ext i j
    exact border h hz hq _ _
  rw [e,det_mul_column (fun i : Fin (n+1) => scaleRow x b i.val) _,Fin.prod_univ_succ]
  simp [scaleRow,prod_mul_distrib,wt]

end InvPascal
