import Grid
open PowerSeries
noncomputable section
namespace Jacob

abbrev Bi := PowerSeries (PowerSeries ℚ)

def series (u : ℕ → ℕ → ℚ) : Bi := mk fun i => mk (u i)
def divisor : Bi := 1-X^3-C (C 3*X)*X-C (X^3)

theorem offsetCoeff (u : ℕ → ℕ → ℚ) (a b i j : ℕ) :
    coeff j (coeff i (series u * X^a * C (X^b))) = pad u (i-a) (j-b) := by
  rw [coeff_mul_C,coeff_mul_X_pow',coeff_mul_X_pow']
  by_cases h : a ≤ i ∧ b ≤ j
  · rw [ite_eq_left h.2,ite_eq_left h.1,series,coeff_mk,coeff_mk,
      ←Int.ofNat_sub h.1,←Int.ofNat_sub h.2,pad_nonneg]
  · rw [pad_neg _ (by omega)]
    split_ifs <;> first | rfl | omega

theorem readCoeff (u : ℕ → ℕ → ℚ) (i j : ℕ) :
    coeff j (coeff i (series u * divisor)) = denom (pad u) i j := by
  have e : series u * divisor =
      series u * X^0 * C (X^0) - series u * X^3 * C (X^0) -
      C (C 3) * (series u * X^1 * C (X^1)) - series u * X^0 * C (X^3) := by
    simp [divisor]
    ring
  rw [e]
  simp only [map_sub,coeff_C_mul,offsetCoeff,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    sub_zero,denom]

theorem oneCoeff (i j : ℕ) : coeff j (coeff i (1 : Bi)) = delta i j := by
  by_cases e : i=0 <;> simp [coeff_one,e,delta]

theorem equivalence (u : ℕ → ℕ → ℚ) : series u * divisor = 1 ↔ Expansion u := by
  constructor
  · intro h i j
    by_cases he : i<0 ∨ j<0
    · rw [denom,pad_neg _ he,pad_neg _ (by omega),pad_neg _ (by omega),pad_neg _ (by omega)]
      simp [delta,show ¬(i=0 ∧ j=0) by omega]
    obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
    rw [←readCoeff,h,oneCoeff]
  · intro h
    ext i j
    rw [readCoeff,oneCoeff,h]

theorem actualSeries : series M * divisor = 1 := (equivalence M).mpr represents

end Jacob
