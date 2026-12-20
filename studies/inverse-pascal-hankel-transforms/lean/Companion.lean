import Conjugate
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)
def J := 1-C r*X*Z r
def K := X*J r*inv (1+X)
def Y (n : ℕ) := arr (inv (1+X)) (K r) n

theorem kZero : constantCoeff (K r)=0 := by simp [K]

theorem jEq : J r + C (r+1)*X*J r^2 = 1+X := by
  have e := (auxJac r).2
  unfold J
  simp only [map_neg,map_mul,map_add,map_one,map_ofNat] at e ⊢
  linear_combination -C r*X*e

theorem kMul : K r*(1+X)=X*J r := by
  rw [K,mul_assoc,leftOne (by simp),mul_one]

theorem kQuadratic : K r + C (r+1)*(1+X)*K r^2=X := by
  have e : IsUnit (1+X : PowerSeries R) :=
    ⟨⟨_,_,dvdOne (by simp),leftOne (by simp)⟩,rfl⟩
  apply e.mul_right_cancel
  rw [add_mul,kMul,show C (r+1)*(1+X)*K r^2*(1+X) = C (r+1)*(K r*(1+X))^2 by ring,kMul]
  linear_combination X*jEq r

theorem yLeft (n : ℕ) : Y r n * A (r+1) n = 1 := by
  let L := 1-C (r+1)*K r^2
  have e : 1+K r = (1+X)*L := by unfold L; linear_combination kQuadratic r
  have d : K r*(1+C (r+1)*K r) = X*L := by unfold L; linear_combination kQuadratic r
  have q := compInv (g:=1-C (r+1)*X^2) (kZero r) (by simp)
  rw [map_sub,map_one,map_mul (compose _),compC,map_pow,compX] at q
  rw [Y,A,multiply _ _ (kZero r)]
  simp only [map_mul (compose _),map_add (compose _),map_one (compose _),compX,compC]
  rw [e,d,mul_assoc (1+X),mul_assoc X L]
  change L*compose (kZero r) _ = 1 at q
  rw [q,mul_one,mul_one,leftOne (by simp),ident]

theorem yConjugate (n : ℕ) : Y r n = S (0:R) n * S r n * bin n := by
  have e : bin n * Y r n = S r n * bin n := by
    have q := mul_eq_one_comm.mp (yLeft r n)
    rw [←one_mul (bin n * Y r n), ←Tleft r n, mul_assoc,←mul_assoc (T r n),conjugate,
      mul_assoc (bin n),q,mul_one]
  rw [mul_assoc,←e,←mul_assoc,←binEq,Tleft,one_mul]

theorem ySeries (n : ℕ) : hankel (diag (inv (1+X)) (K r)) n=other r n := by
  have e : 1-X*K r=twist r (Z r)*inv (1+X) := by
    have eq : (1-X*K r)*(1+X)=twist r (Z r) := by
      rw [sub_mul,mul_assoc X,kMul,J,twist]
      ring
    rw [←eq,mul_assoc,dvdOne (by simp),mul_one]
  have eq : diag (inv (1+X)) (K r) = inv (twist r (Z r)) := by
    apply diagonalSeries (kZero r)
    rw [e,←mul_assoc,leftOne (by simp [twist]),one_mul]
  rw [eq]
  exact companion _ _ _ (leftOne (by simp [twist])) (auxJac r) _

end InvPascal
