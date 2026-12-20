import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace ColumnHooks
open Finset PowerSeries

abbrev Series := PowerSeries ℤ

def U (j : ℕ) : Series := 1 - X ^ j
def E (j : ℕ) : Series := mk fun i ↦ if j ∣ i then 1 else 0
def poch (d n : ℕ) : Series := ∏ i ∈ range n, U (d + i + 1)
def P (n : ℕ) : Series := ∏ i ∈ range n, E (i + 1)
def B (d n : ℕ) : Series := poch d n * P n

theorem U_E {j : ℕ} (hj : 0 < j) : U j * E j = 1 := by
  ext i
  rw [U, sub_mul, one_mul, map_sub, coeff_X_pow_mul', E, coeff_one, coeff_mk]
  by_cases h : j ≤ i
  · have he : j ∣ i - j ↔ j ∣ i := by
      have hh := @Nat.dvd_add_self_right j (i - j)
      rwa [Nat.sub_add_cancel h, iff_comm] at hh
    simp only [ite_eq_left h, coeff_mk, he, ite_eq_right (show i ≠ 0 by omega), sub_self]
  rw [ite_eq_right h, sub_zero]
  by_cases hi : i = 0
  · simp [hi]
  rw [ite_eq_right hi, ite_eq_right (fun h' => h (Nat.le_of_dvd (by omega) h'))]

theorem U_cancel {j : ℕ} {a b : Series} (hj : 0 < j) (h : U j * a = U j * b) :
    a = b := by
  have he := congrArg (fun x => x * E j) h
  simpa only [mul_right_comm (U j) _ (E j), U_E hj, one_mul] using he

@[simp] theorem P_zero : P 0 = 1 := by simp [P]
@[simp] theorem poch_zero (d : ℕ) : poch d 0 = 1 := by simp [poch]
@[simp] theorem B_zero (d : ℕ) : B d 0 = 1 := by simp [B]

theorem P_succ (n : ℕ) : P (n+1) = P n * E (n+1) := prod_range_succ _ _
theorem poch_succ (d n : ℕ) : poch d (n+1) = poch d n * U (d+n+1) :=
  prod_range_succ _ _
theorem poch_head (d n : ℕ) : poch d (n+1) = poch (d+1) n * U (d+1) := by
  simp only [poch, prod_range_succ', Nat.add_zero, Nat.add_right_comm d 1, ← Nat.add_assoc]

theorem UP (n : ℕ) : U (n+1) * P (n+1) = P n := by
  rw [P_succ, mul_left_comm, U_E (by omega), mul_one]

theorem poch_inv (n : ℕ) : poch 0 n * P n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [poch_succ, zero_add, mul_assoc, UP, ih]

theorem UB (d n : ℕ) : U (n+1) * B d (n+1) = U (d+n+1) * B d n := by
  rw [B, mul_left_comm, UP, poch_succ, B]
  ring

theorem B_step (d n : ℕ) :
    B (d+1) (n+1) = B d (n+1) + X ^ (d+1) * B (d+1) n := by
  apply U_cancel (j := n+1) (by omega)
  rw [mul_add, UB, UB, mul_left_comm (U _), ← sub_eq_iff_eq_add]
  have h : U (d+1) * B (d+1) n = U (d+n+1) * B d n := by
    rw [B, ← mul_assoc, mul_comm (U _), ← poch_head, poch_succ, B]
    ring
  rw [← h, show d+1+n+1 = d+1+(n+1) by omega, U, U, U, pow_add]
  ring

end ColumnHooks
