import Common
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (g f : PowerSeries R)

def compose {h : PowerSeries R} (z : constantCoeff h=0) :
    PowerSeries R →ₐ[R] PowerSeries R :=
  substAlgHom (a:=h) (HasSubst.of_constantCoeff_zero z)

theorem compX {h : PowerSeries R} (z : constantCoeff h=0) : compose z X=h :=
  by rw [compose,coe_substAlgHom];exact subst_X (a:=h) (R:=R) (HasSubst.of_constantCoeff_zero z)

theorem compC {h : PowerSeries R} (z : constantCoeff h=0) (r : R) : compose z (C r)=C r :=
  by rw [compose,coe_substAlgHom];exact subst_C (a:=h) r

theorem truncEq (n : ℕ) : (↑(trunc n f) : PowerSeries R) =
    ∑ k ∈ range n, C (coeff k f)*X^k := by
  ext j
  simp [Polynomial.coeff_coe,coeff_trunc,map_sum,coeff_C_mul,coeff_X_pow,mul_ite]

theorem vanish {h : PowerSeries R} (z : constantCoeff h=0) {n k : ℕ} (e : n<k) :
    coeff n (g*h^k) = 0 := by
  obtain ⟨u,rfl⟩ := X_dvd_iff.mpr z
  rw [mul_comm X u,mul_pow,←mul_assoc,coeff_mul_X_pow',ite_eq_right (by omega)]

theorem interp {h : PowerSeries R} (z : constantCoeff h=0) (n N : ℕ) (e : n<N) :
    coeff n (g * compose z f) = ∑ k ∈ range N, coeff n (g*h^k) * coeff k f := by
  conv => lhs; rw [eq_shift_mul_X_pow_add_trunc N f,truncEq,map_add,map_mul (compose z),map_pow (compose z),compX,
    map_sum,mul_add,←mul_assoc,map_add,vanish _ z e,zero_add,mul_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul (compose z),compC,map_pow (compose z),compX,mul_comm (C _),←mul_assoc,coeff_mul_C]

def arr (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeff i.val (g*f^j.val)

theorem multiply (z : constantCoeff f=0) (p q : PowerSeries R) (n : ℕ) :
    arr g f n * arr p q n = arr (g*compose z p) (compose z q) n := by
  ext i j
  simp only [Matrix.mul_apply,arr,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => coeff i.val (g*f^k) * coeff k (p*q^j.val)),
    ←interp g (p*q^j.val) z _ n i.isLt,map_mul (compose z),map_pow (compose z),mul_assoc]

theorem ident (n : ℕ) : arr 1 X n = (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp [arr,coeff_X_pow,Matrix.one_apply,Fin.ext_iff]

end InvPascal
