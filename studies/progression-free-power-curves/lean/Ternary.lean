import Sphere
namespace Curved
noncomputable section

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => x%2 + 3*encode d (x/2)

theorem narrow (d x : ℕ) : 2*encode d x < 3^d := by
  induction d generalizing x with
  | zero => simp [encode]
  | succ d ih =>
    specialize ih (x/2)
    rw [encode,pow_succ]
    omega

theorem ternary {d x y z : ℕ} (hx : x<2^d) (hy : y<2^d) (hz : z<2^d)
    (h : encode d x+encode d z=2*encode d y) : x=y ∧ z=y := by
  induction d generalizing x y z with
  | zero => simp only [pow_zero] at *;omega
  | succ d ih =>
    simp only [pow_succ] at hx hy hz
    simp only [encode] at h
    obtain ⟨p,q⟩ := ih (x:=x/2) (y:=y/2) (z:=z/2) (by omega) (by omega)
      (by omega) (by omega)
    rw [p,q] at h
    omega

def half (m : ℕ) := 2^m
def shade (m x : ℕ) := color (half m) (m+1) x
def code (m x : ℕ) := encode (4*(m+1)) (shade m x)
def cell (m x : ℕ) := code m x + 3^(4*(m+1))*x

theorem shade_lt (m x : ℕ) : shade m x < 2^(4*(m+1)) := by
  have hu : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
  have hs := size (half m) (m+1) x (by unfold half;positivity)
  have e : 2*half m = 2^(m+1) := (pow_succ' 2 m).symm
  rw [e] at hs
  have h : energy (half m) (m+1) x + 1 ≤ 2^(m+1)*(2^(m+1))^2 := by
    have p := Nat.mul_le_mul_right ((2^(m+1))^2) hu
    have q : 1 ≤ (2^(m+1))^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have k : 2^(4*(m+1)) = 2^(m+1)*(2^(m+1)*(2^(m+1))^2) := by
    rw [Nat.mul_comm 4,pow_mul]
    ring
  rw [k]
  unfold shade color
  have a := Nat.mul_le_mul_left (2^(m+1)) h
  rw [Nat.mul_add,mul_one] at a
  exact lt_of_lt_of_le (by have := bits (half m) (m+1) x;omega) a

theorem noCell {m x y z : ℕ} (hx : x<2^((m+1)^2)) (hy : y<2^((m+1)^2))
    (h : cell m x+cell m z=2*cell m y) : x=y := by
  have u : 2*code m x < 3^(4*(m+1)) := narrow _ _
  have v : 2*code m y < 3^(4*(m+1)) := narrow _ _
  have w : 2*code m z < 3^(4*(m+1)) := narrow _ _
  unfold cell at h
  obtain ⟨e,f⟩ := separate h (by omega) (by omega)
  obtain ⟨i,j⟩ := ternary (shade_lt m x) (shade_lt m y) (shade_lt m z) e
  have b : (2*half m)^(m+1) = 2^((m+1)^2) := by
    rw [show 2*half m = 2^(m+1) from (pow_succ' 2 m).symm,←pow_mul,sq]
  exact exclude (b:=half m) (d:=m+1) (by unfold half;positivity)
    (by rwa [b]) (by rwa [b]) f i j

end
end Curved
