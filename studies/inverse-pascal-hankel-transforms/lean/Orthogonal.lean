import Jacobi
open Finset Polynomial
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

abbrev Form (R : Type*) [CommRing R] := R[X] →ₗ[R] R

def mu (F : PowerSeries R) : Form R :=
  lsum fun i => PowerSeries.coeff i F • LinearMap.id

theorem mono (F : PowerSeries R) (i : ℕ) : mu F (X^i) = PowerSeries.coeff i F := by
  rw [mu,lsum_apply,←monomial_one_right_eq_X_pow,sum_monomial_index] <;> simp

theorem scale (f : Form R) (a : R) (p : R[X]) : f (C a*p)=a*f p := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

def OP (a c b : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X-C a
  | i+2 => (X-C c)*OP a c b (i+1)-C b*OP a c b i

theorem bound (a c b : R) : ∀ i, (OP a c b i).natDegree ≤ i
  | 0 => by simp [OP]
  | 1 => by simpa only [OP] using (natDegree_sub_le (X : R[X]) (C a)).trans (max_le natDegree_X_le (by simp))
  | n+2 => by
    rw [OP]
    apply (natDegree_sub_le_of_le (natDegree_mul_le_of_le
      ((natDegree_sub_le (X : R[X]) (C c)).trans (max_le natDegree_X_le (by simp))) (bound _ _ _ (n+1)))
      ((natDegree_C_mul_le _ _).trans (bound _ _ _ n))).trans
    omega

theorem lead (a c b : R) : ∀ i, (OP a c b i).coeff i = 1
  | 0 => by simp [OP]
  | 1 => by simp [OP]
  | i+2 => by
    rw [OP,sub_mul,coeff_sub,coeff_sub,coeff_X_mul,lead _ _ _ (i+1),coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((bound a c b (i+1)).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((bound a c b i).trans_lt (by omega))]
    ring

variable {F V : PowerSeries R} {a c b : R}

theorem pair (h : Jacobi F V a c b) (i j : ℕ) :
    mu F (X^i*OP a c b j) = PowerSeries.coeff i (col F V b j) := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => simp [OP,col,mono]
  | one =>
    rw [OP,mul_sub,mul_comm (X^i) (C a),←pow_succ,map_sub,scale,mono,mono,start h]
    ring
  | more j ha hb =>
    rw [OP,mul_sub,←mul_assoc,mul_sub,mul_comm (X^i) (C c),←pow_succ,sub_mul,mul_assoc (C c),
      mul_left_comm (X^i) (C b),map_sub,map_sub,scale,scale,hb,hb,ha,colstep h]
    ring

theorem ortho (h : Jacobi F V a c b) (i j : ℕ) :
    mu F (OP a c b i*OP a c b j) = if i=j then b^i else 0 := by
  have aux (k l : ℕ) (e : k ≤ l) :
      mu F (OP a c b k * OP a c b l) = PowerSeries.coeff k (col F V b l) := by
    have hp := as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (bound a c b k))
    conv => lhs;rw [hp]
    rw [sum_mul,map_sum,sum_range_succ,sum_eq_zero]
    · rw [zero_add,mul_assoc,scale,lead,one_mul,pair h]
    · intro t ht
      rw [mul_assoc,scale,pair h,colHigh _ _ _ (lt_of_lt_of_le (mem_range.mp ht) e),mul_zero]
  rcases lt_trichotomy i j with e|e|e
  · rw [aux _ _ e.le,colHigh _ _ _ e,ite_eq_right e.ne]
  · subst j
    rw [aux _ _ le_rfl,colDiag h,ite_eq_left rfl]
  · rw [mul_comm,aux _ _ e.le,colHigh _ _ _ e,ite_eq_right e.ne']

end InvPascal
