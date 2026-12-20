import Split
open PowerSeries
noncomputable section
namespace Jacob

def gapPoly (r : ℕ) (x : ℚ) := if r=2 then -(x*(x-1)*(x-2)/3) else 0
def gap (n : ℕ) := (-1:ℚ)^n * gapPoly (n%3) ↑(n/3)

theorem fourthGap (r : ℕ) (x : ℚ) :
    gapPoly r (x+4) - 4*gapPoly r (x+3) + 6*gapPoly r (x+2) - 4*gapPoly r (x+1) +
    gapPoly r x = 0 := by
  unfold gapPoly
  split_ifs <;> ring

theorem shiftGap (i t : ℕ) : gap (i+3*t) =
    (-1:ℚ)^i*(-1)^t * gapPoly (i%3) (↑(i/3)+t) := by
  rw [gap,show (i+3*t)%3=i%3 by omega,show (i+3*t)/3=i/3+t by omega,
    Nat.cast_add,pow_add,pow_mul]
  norm_num

theorem gapRecurrence (i : ℕ) : gap (i+12)+4*gap (i+9)+6*gap (i+6)+
    4*gap (i+3)+gap i = 0 := by
  rw [shiftGap i 4,shiftGap i 3,shiftGap i 2,shiftGap i 1,gap]
  push_cast
  linear_combination (-1:ℚ)^i * fourthGap (i%3) ↑(i/3)


def gapFactor (n : ℕ) (d : ℕ) := if d≤n then gap (n-d) else 0

theorem expandedGap (n : ℕ) :
    coeff n (mk gap * denominator) =
      gap n + 4*gapFactor n 3 + 6*gapFactor n 6 + 4*gapFactor n 9 + gapFactor n 12 := by
  rw [clear]
  simp only [map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,gapFactor]

theorem largeGap (n : ℕ) :
    coeff (n+12) (mk gap * denominator) = coeff (n+12) (C (2:ℚ)*X^11) := by
  rw [expandedGap]
  have e : coeff (n+12) (C (2:ℚ)*X^11) = 0 := by
    simp only [coeff_C_mul,coeff_X_pow]
    simp
  rw [e]
  simp only [gapFactor,ite_eq_left (show 3 ≤ n+12 by omega),ite_eq_left (show 6 ≤ n+12 by omega),
    ite_eq_left (show 9 ≤ n+12 by omega),ite_eq_left (show 12 ≤ n+12 by omega),
    show n+12-3=n+9 by omega,show n+12-6=n+6 by omega,show n+12-9=n+3 by omega,Nat.add_sub_cancel]
  exact gapRecurrence n

set_option maxHeartbeats 1500000 in
theorem earlyGap (n : Fin 12) :
    coeff n.val (mk gap * denominator) = coeff n.val (C (2:ℚ)*X^11) := by
  rw [expandedGap]
  simp only [coeff_C_mul,coeff_X_pow]
  fin_cases n <;> norm_num [gapFactor,gap,gapPoly]

theorem gfGap : mk gap * denominator = (C (2:ℚ)*X^11) := by
  ext n
  by_cases h : n<12
  · exact earlyGap ⟨n,h⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 12≤n by omega)
    exact largeGap k


theorem gapFormula (n : ℕ) : coeff n claimed = answer n + gap n := by
  have e : C 2*(invOfUnit denominator 1*X^11) = mk gap := by
    rw [mul_comm (invOfUnit denominator 1),←mul_assoc,←gfGap,mul_assoc,
      mul_invOfUnit _ _ (by simp [denominator]),mul_one]
  rw [mismatch,e,map_add,extract,coeff_mk]

theorem whenGap (n : ℕ) : gap n ≠ 0 ↔ n%3=2 ∧ 11 ≤ n := by
  unfold gap gapPoly
  by_cases e : n%3=2
  · rw [ite_eq_left e,and_iff_right e]
    constructor
    · intro h
      by_contra hc
      rcases (show n/3=0 ∨ n/3=1 ∨ n/3=2 by omega) with f|f|f <;> norm_num [f] at h
    · intro h
      have h3 : (3:ℚ) ≤ ↑(n/3) := by exact_mod_cast (show 3≤n/3 by omega)
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      apply neg_ne_zero.mpr
      have : (0:ℚ) < ↑(n/3)-2 := by linarith
      have : (0:ℚ) < ↑(n/3)-1 := by linarith
      have : (0:ℚ) < ↑(n/3) := by linarith
      positivity
  · simp [e]

end Jacob
