import Residues
open Finset Polynomial
noncomputable section
namespace Jacob

def answer (n : ℕ) := (-1:ℚ)^n * closed (n%3) ↑(n/3)

theorem small (n : ℕ) : (lastFive n).det = 108 * closed (n%3) ↑(n/3) := by
  have e (t r : ℕ) (hr : r < 3) : (lastFive (3*t+r)).det = 108 * closed r ↑t := by
    rw [evalFive]
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · simpa using det0 t
    · simpa using det1 t
    · simpa using det2 t
  simpa [Nat.div_add_mod] using e (n/3) (n%3) (by omega)

theorem hankelClosed (n : ℕ) : (Hankel part n).det = answer n := by
  have h := small n
  rw [reduction] at h
  have e : ((-1:ℚ)^n)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  unfold answer
  linear_combination (-1:ℚ)^n / 108 * h - (Hankel part n).det * e

theorem fourth (r : ℕ) (x : ℚ) :
    closed r (x+4) - 4*closed r (x+3) + 6*closed r (x+2) - 4*closed r (x+1) +
    closed r x = 0 := by
  unfold closed
  split_ifs <;> ring

theorem shiftAnswer (i t : ℕ) : answer (i+3*t) =
    (-1:ℚ)^i*(-1)^t * closed (i%3) (↑(i/3)+t) := by
  rw [answer,show (i+3*t)%3=i%3 by omega,show (i+3*t)/3=i/3+t by omega,
    Nat.cast_add,pow_add,pow_mul]
  norm_num

theorem recurrence (i : ℕ) : answer (i+12)+4*answer (i+9)+6*answer (i+6)+
    4*answer (i+3)+answer i = 0 := by
  rw [shiftAnswer i 4,shiftAnswer i 3,shiftAnswer i 2,shiftAnswer i 1,answer]
  push_cast
  linear_combination (-1:ℚ)^i * fourth (i%3) ↑(i/3)

end Jacob
