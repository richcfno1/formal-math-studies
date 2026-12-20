import Global

namespace PrimeMap

def Y (d : ℕ) : ℕ := 2^(4*d)
def U (d : ℕ) : ℕ := 2^(Y d ^ 4)
def M (d : ℕ) := (d+1) * (Y d).factorial
def L (d : ℕ) := 6*Y d ^ 8
def D (k B : ℕ) := 4*k*(B+1)

variable {d k B : ℕ}

theorem ylarge (hd : 0 < d) : 4 ≤ Y d := by
  exact le_trans (show 4 ≤ 2^2 by decide)
    (Nat.pow_le_pow_right (by decide) (show 2 ≤ 4*d by omega))

theorem ypow (d : ℕ) : d+1 ≤ Y d := by
  have : 4*d < Y d := Nat.lt_two_pow_self
  omega

theorem next (d : ℕ) : U (2*d) = 2^(Y d ^ 8) := by
  have a : Y (2*d) = Y d ^ 2 := by unfold Y; rw [← pow_mul]; ring_nf
  rw [U,a,← pow_mul]

theorem eight (hd : 0 < d) : 8 ≤ U d := by
  have e : 4 ≤ Y d := ylarge hd
  have a : 3 ≤ Y d ^ 4 := le_trans (show 3 ≤ 4^4 by decide) (Nat.pow_le_pow_left e _)
  exact Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) a

theorem upow (d : ℕ) : d ≤ U d := by
  have e := ypow d
  have a : Y d ≤ Y d ^ 4 := by
    simpa using Nat.pow_le_pow_right (show 0 < Y d by omega) (show 1 ≤ 4 by decide)
  exact (le_trans (show d ≤ Y d by omega) a).trans Nat.lt_two_pow_self.le

theorem L_pos (d : ℕ) : 0 < L d := by unfold L Y; positivity

theorem total_error (hd : 0 < d) : L d * (M d + d) ≤ U d := by
  let y := Y d
  have a : 4 ≤ y := ylarge hd
  have b : d+1 ≤ y := ypow d
  have c : y ≤ 2^y := Nat.lt_two_pow_self.le
  have v : 1 ≤ y^y := Nat.succ_le_of_lt (pow_pos (show 0 < y by omega) _)
  have t : M d ≤ y*y^y := Nat.mul_le_mul b (Nat.factorial_le_pow y)
  have s : d ≤ y*y^y := le_trans (show d ≤ y by omega) (Nat.le_mul_of_pos_right _ v)
  have e : 4+9*y+y^2 ≤ y^4 := by
    have r : 16 ≤ y^2 := Nat.pow_le_pow_left a 2
    have r' : 4*y ≤ y^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (y^2) r]
  calc
    L d * (M d + d) ≤ 2^3*y^8 * (2*y*y^y) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (show 6 ≤ 2^3 by decide)) (by rw [mul_assoc]; omega)
    _ ≤ 2^3*(2^y)^8 * (2*(2^y)*(2^y)^y) := by gcongr
    _ = 2^(4+9*y+y^2) := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_succ',← pow_add,← pow_add]
      ring_nf
    _ ≤ U d := Nat.pow_le_pow_right (by decide) e

theorem D_size (hk : 0 < k) (B : ℕ) : (k+2)*B + k+3 ≤ D k B := by
  unfold D
  nlinarith

theorem D_double (k B : ℕ) : D (2*k) B = 2 * D k B := by unfold D; ring

theorem D_pos (hk : 0 < k) (B : ℕ) : 0 < D k B := by unfold D; positivity

end PrimeMap
