import Generating
open PowerSeries
noncomputable section
namespace Jacob

def printed : PowerSeries ℚ :=
  1-C 9*X-C 9*X^2-C 5*X^3+C 54*X^4-C 11*X^5-C 5*X^6-C 9*X^7-C 3*X^8+X^9+X^11

def claimed := printed * invOfUnit denominator 1

theorem mismatch : claimed = quotient + C 2*(invOfUnit denominator 1*X^11) := by
  unfold claimed printed quotient numerator
  simp only [map_ofNat]
  ring

theorem eleven : coeff 11 claimed = 83 := by
  have h : constantCoeff denominator = ↑(1 : ℚˣ) := by simp [denominator]
  have e := congrArg constantCoeff (mul_invOfUnit _ _ h)
  rw [map_mul,h,Units.val_one,one_mul,map_one] at e
  rw [mismatch,map_add,extract,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by decide),
    Nat.sub_self,coeff_zero_eq_constantCoeff,e]
  norm_num [answer,closed]

def unit3 : PowerSeries ℚ := 1+X^3
def f1 := (1-C 6*X^3+X^6) * invOfUnit (unit3^3) 1
def f2 := -C 9*f1* invOfUnit unit3 1
def f3 := (-C 9-C 2*X^3-X^6) * invOfUnit (unit3^3) 1

theorem firstSplit : f1*unit3^3 = 1-C 6*X^3+X^6 := by
  rw [f1,mul_assoc,invOfUnit_mul _ _ (by simp [unit3]),mul_one]

theorem secondSplit : f2*unit3 = -C 9*f1 := by
  rw [f2,mul_assoc,invOfUnit_mul _ _ (by simp [unit3]),mul_one]

theorem auxSplit : f3*unit3^3 = -C 9-C 2*X^3-X^6 := by
  rw [f3,mul_assoc,invOfUnit_mul _ _ (by simp [unit3]),mul_one]

theorem byUnit (g h : PowerSeries ℚ) (k : ℕ) (e : g * unit3^k = h * unit3^k) : g=h := by
  have s := congrArg (fun p => p*invOfUnit (unit3^k) 1) e
  simpa only [mul_assoc,mul_invOfUnit _ _ (show constantCoeff (unit3^k) = ↑(1:ℚˣ) by simp [unit3]),
    mul_one] using s

theorem thirdSplit : X^3 * f3 = f1-1 := by
  apply byUnit _ _ 3
  rw [mul_assoc,auxSplit,sub_mul,firstSplit]
  simp only [unit3,map_ofNat]
  ring

theorem splitIdentity : f1+X*f2+X^2*f3 = quotient := by
  have h : quotient*unit3^4=numerator := by
    have d : unit3^4=denominator := rfl
    rw [d,quotient,mul_assoc,invOfUnit_mul _ _ (by simp [denominator]),mul_one]
  apply byUnit _ _ 4
  rw [h,add_mul,add_mul,mul_assoc X,mul_assoc (X^2),pow_succ unit3 3,
    ←mul_assoc,firstSplit,←mul_assoc f3,auxSplit]
  rw [mul_comm (unit3^3),←mul_assoc f2,secondSplit,mul_assoc (-C 9),firstSplit]
  simp only [numerator,unit3,map_ofNat]
  ring

end Jacob
