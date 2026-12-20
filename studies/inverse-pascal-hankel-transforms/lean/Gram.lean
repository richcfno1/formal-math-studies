import Orthogonal
open Finset Polynomial
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

open Matrix

def Gram (F : PowerSeries R) (P : ℕ → R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => mu F (P i.val * P j.val)

def base (P : ℕ → R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (P i.val).coeff j.val

theorem gramDet (F : PowerSeries R) (P : ℕ → R[X])
    (hp : ∀ i, (P i).natDegree ≤ i) (ht : ∀ i, (P i).coeff i = 1) (n : ℕ) :
    (H F n).det = (Gram F P n).det := by
  have e (p : R[X]) (h : p.natDegree < n) (q : R[X]) :
      mu F (p*q) = ∑ i : Fin n, p.coeff i.val * mu F (X^i.val*q) := by
    conv => lhs;rw [as_sum_range_C_mul_X_pow' _ h,sum_mul,map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i*mu F (X^i*q))]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,scale]
  have l (i j : Fin n) : (base P n * H F n) i j = mu F (P i.val*X^j.val) := by
    rw [Matrix.mul_apply,e _ ((hp _).trans_lt i.isLt)]
    exact sum_congr rfl fun k _ => by rw [←pow_add,mono];rfl
  have eq : Gram F P n = base P n * H F n * (base P n).transpose := by
    ext i j
    rw [Gram,of_apply,mul_comm,e _ ((hp _).trans_lt j.isLt),Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [l,mul_comm (X^k.val),mul_comm]
    rfl
  have tri : (base P n).IsLowerTriangular := fun i j h =>
    coeff_eq_zero_of_natDegree_lt ((hp i.val).trans_lt h)
  have d : (base P n).det=1 := by
    rw [det_of_isLowerTriangular _ tri]
    simp [base,ht]
  rw [eq,det_mul,det_mul,det_transpose,d,one_mul,mul_one]

theorem wt (b : R) (n : ℕ) : ∏ i : Fin n, b^i.val = b^(n.choose 2) := by
  rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i)]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

variable {F V : PowerSeries R} {a c b : R}

theorem xpair (h : Jacobi F V a c b) (i j : ℕ) :
    mu F (X*(OP a c b i*OP a c b j)) =
      ((if i=j then if i=0 then a else c else 0) + (if i=j+1 then 1 else 0)
        + (if i+1=j then b else 0)) * b^i := by
  have e : ∀ k, X*OP a c b (k+1) =
      OP a c b (k+2) + C c*OP a c b (k+1) + C b*OP a c b k := by
    intro k
    rw [show OP a c b (k+2) = (X-C c)*OP a c b (k+1)-C b*OP a c b k by rw [OP]]
    ring
  rw [mul_comm (OP _ _ _ i),←mul_assoc]
  cases j with
  | zero =>
    have u : X*OP a c b 0 = OP a c b 1 + C a*OP a c b 0 := by simp [OP]
    rw [u,add_mul,mul_assoc (C a),map_add,scale,mul_comm (OP _ _ _ 1),
      mul_comm (OP _ _ _ 0),ortho h,ortho h]
    split_ifs <;> first | contradiction | omega | ring
  | succ j =>
    rw [e,add_mul,add_mul,mul_assoc (C c),mul_assoc (C b),map_add,map_add,scale,scale,
      mul_comm (OP _ _ _ (j+2)),mul_comm (OP _ _ _ (j+1)),mul_comm (OP _ _ _ j),
      ortho h,ortho h,ortho h]
    split_ifs <;> first | omega | ring

end InvPascal
