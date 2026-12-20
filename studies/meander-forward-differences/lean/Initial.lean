import Threshold

open Real MeasureTheory
noncomputable section
namespace Zhao

/-- A short prefix, authenticated against the original recurrence below. -/
def tab (i : ℕ) : ℕ := [1, 1, 2, 5, 13, 35, 96, 267, 750, 2123, 6046, 17303, 49721, 143365, 414584, 1201917, 3492117, 10165779, 29643870, 86574831, 253188111, 741365049, 2173243128, 6377181825, 18730782252, 55062586341, 161995031226, 476941691177, 1405155255055, 4142457992363, 12219350698880, 36064309311811, 106495542464222, 314626865716275, 929947027802118, 2749838618630271][i]?.getD 0

def four (i : ℕ) : ℤ := (tab (i+4):ℤ) - 4*tab (i+3) + 6*tab (i+2) - 4*tab (i+1) + tab i

set_option maxHeartbeats 1000000 in
theorem checked_steps :
    ∀ t : Fin 34, (t.val+2)*tab (t.val+2) =
      2*(t.val+2)*tab (t.val+1) + 3*t.val*tab t.val := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem checked_signs :
    ∀ t : Fin 29, 3 ≤ t.val →
      0 < four t.val ∧ four (t.val+1)^2 < four t.val * four (t.val+2) := by
  decide +kernel

theorem table_ok {A : ℕ → ℝ} (h : Source A) {i : ℕ} (hi : i ≤ 35) :
    A i = (tab i:ℝ) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [h.zero,show tab 0=1 by decide,Nat.cast_one]
  | one => rw [h.one,show tab 1=1 by decide,Nat.cast_one]
  | more n h₁ h₂ =>
    have ht : (n+2)*tab (n+2) = 2*(n+2)*tab (n+1)+3*n*tab n :=
      checked_steps ⟨n,by omega⟩
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    rw [h.step, h₁ (by omega), h₂ (by omega)]
    exact_mod_cast ht.symm

theorem table_four {A : ℕ → ℝ} (h : Source A) {i : ℕ} (hi : i ≤ 31) :
    delta A 4 i = (four i:ℝ) := by
  have hh (t : ℕ) (ht : t ≤ 35) := table_ok h ht
  simp only [delta]
  rw [hh (i+4) (by omega),hh (i+3) (by omega),hh (i+2) (by omega),
    hh (i+1) (by omega),hh i (by omega),four]
  push_cast
  ring

theorem initial {A : ℕ → ℝ} (h : Source A) {i : ℕ} (hi : 3 ≤ i) (hu : i < 29) :
    0 < delta A 4 i ∧ delta A 4 (i+1)^2 < delta A 4 i * delta A 4 (i+2) := by
  rw [table_four h (by omega),table_four h (by omega),table_four h (by omega)]
  have hh : 0 < four i ∧ four (i+1)^2 < four i * four (i+2) := checked_signs ⟨i,hu⟩ hi
  exact_mod_cast hh

theorem obstruction {A : ℕ → ℝ} (h : Source A) :
    delta A 4 2 * delta A 4 4 < delta A 4 3 ^ 2 := by
  rw [table_four h (by omega),table_four h (by omega),table_four h (by omega)]
  exact_mod_cast (show four 2 * four 4 < four 3 ^ 2 by decide)

end Zhao
