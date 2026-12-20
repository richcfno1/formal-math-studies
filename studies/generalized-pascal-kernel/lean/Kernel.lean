import Frame
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

variable (c : ℕ → R) (A B : R)

def kernel (n : ℕ) : R[X][X] :=
  ∑ i ∈ range (n+1), C (Q c A B i) * (T c A B n i).map C

def numerator (U : ℕ → R[X]) (n : ℕ) : R[X][X] :=
  C (U (n+1)) * (U n).map C - C (U n) * (U (n+1)).map C

theorem kernelSucc (n : ℕ) :
    kernel c A B (n+1) =
    C (Q c A B (n+1)) * (P c A B (n+1)).map C + (L A B).map C * kernel c A B n := by
  rw [kernel,sum_range_succ,add_comm,kernel,mul_sum]
  congr 1
  · simp [T]
  · refine sum_congr rfl fun i h => ?_
    rw [Tsucc _ _ _ (Nat.le_of_lt_succ (mem_range.mp h)),Polynomial.map_mul,mul_left_comm]

theorem numeratorStep (n : ℕ) :
    numerator (P c A B) (n+1) =
      (C X-X)*(C (Q c A B (n+1)) * (P c A B (n+1)).map C) +
      (L A B).map C * numerator (P c A B) n := by
  unfold numerator
  rw [P,Q,L]
  simp only [map_sub,map_mul,map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_C]
  ring

theorem equation (n : ℕ) : (C X-X)*kernel c A B n = numerator (P c A B) n := by
  induction n with
  | zero =>
    simp [kernel,T,P,Q,numerator]
  | succ n ih =>
    rw [kernelSucc,numeratorStep,mul_add,mul_left_comm (C X-X) ((L A B).map C),ih]

theorem cancel (a : R) (p q : R[X]) (h : (C a-X)*p = (C a-X)*q) : p=q := by
  have hh : (X-C a) * (p-q) = 0 := by
    rw [← neg_sub, _root_.neg_mul, mul_sub,h,sub_self,neg_zero]
  exact sub_eq_zero.mp ((monic_X_sub_C a).mem_nonZeroDivisors.1 _ hh)

theorem quotientUnique (n : ℕ) (K : R[X][X]) (h : (C X-X)*K = numerator (P c A B) n) :
    K = kernel c A B n := by
  exact cancel X _ _ (h.trans (equation c A B n).symm)

def matrixOf (n : ℕ) (K : R[X][X]) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => (K.coeff j.val).coeff i.val

def leftMat (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => (Q c A B i.val).coeff j.val

theorem leftDet (n : ℕ) : (leftMat c A B n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [leftMat,topQ]
  · intro i j h
    exact coeff_eq_zero_of_natDegree_lt ((degreeQ c A B i.val).trans_lt h)

theorem kernelFactor (n : ℕ) : matrixOf n (kernel c A B n) =
    (leftMat c A B n).transpose * rightMat A B c n := by
  ext i j
  simp only [matrixOf,Matrix.of_apply,kernel,finsetSum_coeff,coeff_C_mul,coeff_map,
    Matrix.mul_apply,Matrix.transpose_apply,leftMat,rightMat]
  rw [Fin.sum_univ_eq_sum_range (fun t => (Q c A B t).coeff i.val * (T c A B n t).coeff j.val)]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm,coeff_C_mul,mul_comm]

theorem universal (n : ℕ) (K : R[X][X]) (h : (C X-X)*K = numerator (P c A B) n) :
    (matrixOf n K).det = ∏ k ∈ range n, prod c A B (k+1) := by
  rw [quotientUnique c A B n K h,kernelFactor,Matrix.det_mul,Matrix.det_transpose,leftDet,one_mul,detRight]

end Barry
