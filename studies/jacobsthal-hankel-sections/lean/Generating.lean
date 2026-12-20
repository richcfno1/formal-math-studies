import Closed
open PowerSeries
noncomputable section
namespace Jacob

def numerator : PowerSeries ℚ :=
  1-C 9*X-C 9*X^2-C 5*X^3+C 54*X^4-C 11*X^5-C 5*X^6-C 9*X^7-C 3*X^8+X^9-X^11

def denominator : PowerSeries ℚ := (1+X^3)^4
def quotient := numerator * invOfUnit denominator 1

theorem clear (s : PowerSeries ℚ) :
    s*denominator = s+C 4*(s*X^3)+C 6*(s*X^6)+C 4*(s*X^9)+s*X^12 := by
  unfold denominator
  simp only [map_ofNat]
  ring

def prefactor (n : ℕ) (d : ℕ) := if d≤n then answer (n-d) else 0

theorem expanded (n : ℕ) :
    coeff n (mk answer * denominator) =
      answer n + 4*prefactor n 3 + 6*prefactor n 6 + 4*prefactor n 9 + prefactor n 12 := by
  rw [clear]
  simp only [map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,prefactor]

theorem large (n : ℕ) :
    coeff (n+12) (mk answer * denominator) = coeff (n+12) numerator := by
  rw [expanded]
  have e : coeff (n+12) numerator = 0 := by
    simp only [numerator,map_sub,map_add,coeff_C_mul,coeff_X,coeff_one,coeff_X_pow]
    simp
  rw [e]
  simp only [prefactor,ite_eq_left (show 3 ≤ n+12 by omega),ite_eq_left (show 6 ≤ n+12 by omega),
    ite_eq_left (show 9 ≤ n+12 by omega),ite_eq_left (show 12 ≤ n+12 by omega),
    show n+12-3=n+9 by omega,show n+12-6=n+6 by omega,show n+12-9=n+3 by omega,Nat.add_sub_cancel]
  exact recurrence n

set_option maxHeartbeats 1500000 in
theorem early (n : Fin 12) :
    coeff n.val (mk answer * denominator) = coeff n.val numerator := by
  rw [expanded]
  simp only [numerator,map_sub,map_add,coeff_C_mul,coeff_X,coeff_one,coeff_X_pow]
  fin_cases n <;> norm_num [prefactor,answer,closed]

theorem gf : mk answer * denominator = numerator := by
  ext n
  by_cases h : n<12
  · exact early ⟨n,h⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 12≤n by omega)
    exact large k

theorem extract (n : ℕ) : coeff n quotient = answer n := by
  have h : constantCoeff denominator = ↑(1 : ℚˣ) := by simp [denominator]
  rw [quotient,←gf,mul_assoc,mul_invOfUnit _ _ h,mul_one,coeff_mk]

end Jacob
