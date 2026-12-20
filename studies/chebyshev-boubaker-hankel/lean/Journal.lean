import Boundary
namespace Boubaker
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]
variable (r s : R)

def alt (n : ℕ) := sol r s 1 0 n*(s-1)-sol r s 0 1 n*r

theorem alternate (n : ℕ) : alt r s (n+2) = -alt r s n := by
  simp only [alt,sol];ring

theorem diff (n : ℕ) : d r s (n+1)-d r s n = wave r n * alt r s (n+1) := by
  simp only [d,wedge,sol,alt];ring

theorem waveFour (n : ℕ) : wave r (n+4) = (r^2-2)*wave r (n+2)-wave r n := by
  simp only [wave];ring

theorem recur (n : ℕ) :
    d r s (n+4) - (2-r^2)*d r s (n+2) + d r s n = 0 := by
  induction n with
  | zero => norm_num [d,wedge,sol,wave];ring
  | succ n ih =>
    have c : (d r s (n+4+1)-d r s (n+4)) -
          (2-r^2)*(d r s (n+2+1)-d r s (n+2))+(d r s (n+1)-d r s n)=0 := by
      rw [diff,diff,diff,waveFour,alternate r s (n+3),alternate r s (n+1)]
      ring
    change d r s (n+4+1)-(2-r^2)*d r s (n+2+1)+d r s (n+1)=0
    linear_combination ih+c

def values := mk fun n => d r s (n+1)
def den : PowerSeries R := 1+C (r^2-2)*X^2+X^4
def num : PowerSeries R := 1+C (2-s)*X-C s*X^2-X^3

theorem identity : values r s * den r = num s := by
  ext n
  rw [den,num,mul_add,mul_add,mul_one,←mul_assoc (values r s) (C _),
    map_add,map_add,coeff_mul_X_pow',coeff_mul_X_pow']
  simp only [coeff_mul_C]
  match n with
  | 0 =>
    norm_num [values,d,wedge,sol,wave,coeff_C_mul,coeff_X_pow,coeff_X]
  | 1 | 2 | 3 =>
    norm_num [values,d,wedge,sol,wave,coeff_C_mul,coeff_X_pow,coeff_X]
    ring
  | i+4 =>
    simp [values,coeff_C_mul,coeff_X_pow,coeff_one]
    linear_combination recur r s (i+1)

def expected := num s * inv (den r)

theorem conjecture (n : ℕ) :
    hankel (D r s) n = coeff n (expected r s) := by
  have h : den r * inv (den r) = 1 := dvdOne (by simp [den])
  rw [expected,←identity,mul_assoc,h,mul_one,values,coeff_mk,hankel,determinant]

end
end Boubaker
