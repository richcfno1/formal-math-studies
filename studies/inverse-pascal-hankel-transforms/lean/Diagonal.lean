import Riordan
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

def inv (p : PowerSeries R) := invOfUnit p 1

theorem dvdOne {p : PowerSeries R} (h : constantCoeff p=1) : p*inv p=1 :=
  mul_invOfUnit p 1 h

theorem leftOne {p : PowerSeries R} (h : constantCoeff p=1) : inv p*p=1 :=
  invOfUnit_mul p 1 h

theorem inverseUnique {p q : PowerSeries R} (h : constantCoeff p=1) (e : p*q=1) : q=inv p := by
  rw [←one_mul q,←leftOne h,mul_assoc,e,mul_one]

def diag (g f : PowerSeries R) :=
  mk fun n => ∑ j ∈ range (n/2+1), coeff (n-j) (g*f^j)

theorem diagonalSeries {f g S : PowerSeries R} (z : constantCoeff f=0) (e : S*(1-X*f)=g) :
    diag g f = S := by
  have ex (d : ℕ) : S = S*(X*f)^d + ∑ k ∈ range d, g*(X*f)^k := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ,← e]
      rw [←e] at ih
      linear_combination ih
  ext n
  have h : coeff n S = ∑ k ∈ range (n+1), coeff n (g*(X*f)^k) := by
    conv => lhs;rw [ex (n+1),map_add,vanish _ (by simp) (by omega),zero_add,map_sum]
  rw [diag,coeff_mk,h]
  have u : n/2+1 ≤ n+1 := by omega
  rw [←sum_range_add_sum_Ico _ u,sum_eq_zero (s:=Ico (n/2+1) (n+1)),add_zero]
  · refine sum_congr rfl fun i hi => ?_
    rw [mul_comm X f,mul_pow,←mul_assoc,coeff_mul_X_pow',
      ite_eq_left (by have := mem_range.mp hi;omega)]
  · intro i hi
    obtain ⟨l,t⟩ := mem_Ico.mp hi
    rw [mul_comm X f,mul_pow,←mul_assoc,coeff_mul_X_pow',ite_eq_left (by omega)]
    exact vanish _ z (by omega)

theorem diagEntry (g f : PowerSeries R) (n : ℕ) : coeff n (diag g f) =
    ∑ j : Fin (n/2+1), arr g f (n+1) ⟨n-j.val,by omega⟩ ⟨j.val,by omega⟩ := by
  simp only [diag,coeff_mk,arr,Matrix.of_apply]
  exact (Fin.sum_univ_eq_sum_range (fun j => coeff (n-j) (g * f^j)) _).symm

end InvPascal
