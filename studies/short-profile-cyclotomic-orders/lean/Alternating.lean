import Cube

noncomputable section
namespace Profile
open Polynomial Finset


def B (k : ℕ) : ℤ := (-2)^k
def F (k : ℕ) : ℤ := ∑ j ∈ range (k+1), (3*j+1:ℤ)*B j
def G (k : ℕ) : ℤ := ∑ j ∈ range (k+1), (3*j+2:ℤ)*F j
def D : ℕ → ℤ
  | 0 => 0
  | k+1 => 3*B k*(Nat.choose (k+2) 2:ℤ)

theorem B_next (k : ℕ) : B (k+1)= -2*B k := by simp [B,pow_succ,mul_comm]
theorem F_next (k : ℕ) : F (k+1)=F k+(3*((k:ℤ)+1)+1)*B (k+1) := by
  rw [F,sum_range_succ,Nat.cast_succ];rfl
theorem G_next (k : ℕ) : G (k+1)=G k+(3*((k:ℤ)+1)+2)*F (k+1) := by
  rw [G,sum_range_succ,Nat.cast_succ];rfl

theorem D_next (k : ℕ) : D (k+1)= -2*D k+3*((k:ℤ)+1)*B k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [D,D,B_next,Nat.choose_succ_succ (k+2) 1,Nat.choose_one_right]
    push_cast;ring

theorem B_sign (k : ℕ) : (-1:ℤ)^k*B k=2^k := by
  unfold B
  rw [← mul_pow];norm_num

def posF (k : ℕ) := (-1:ℤ)^k*F k
def posG (k : ℕ) := (-1:ℤ)^k*G k

theorem posF_next (k : ℕ) :
    posF (k+1)=(3*(k:ℤ)+4)*2^(k+1)-posF k := by
  unfold posF
  rw [F_next,← B_sign (k+1),pow_succ]
  ring

theorem posG_next (k : ℕ) :
    posG (k+1)=(3*(k:ℤ)+5)*posF (k+1)-posG k := by
  unfold posG posF
  rw [G_next,pow_succ]
  ring

theorem posF_bounds (k : ℕ) : 0<posF k ∧ posF k≤(3*(k:ℤ)+1)*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [posF_next,pow_succ]
    push_cast
    have h : (0:ℤ)<2^k := by positivity
    have hj : (0:ℤ)≤k*2^k := by positivity
    constructor <;> linarith

theorem posF_increasing (k : ℕ) : posF k<posF (k+1) := by
  rw [posF_next,pow_succ]
  have h : (0:ℤ)<2^k := by positivity
  linarith [(posF_bounds k).2]

theorem posG_bounds (k : ℕ) : 0<posG k ∧ posG k≤(3*(k:ℤ)+2)*posF k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [posG_next]
    push_cast
    constructor <;> nlinarith [posF_increasing k,(posF_bounds k).1]

theorem B_ne (k : ℕ) : B k≠0 := by unfold B;exact pow_ne_zero _ (by decide)
theorem F_ne (k : ℕ) : F k≠0 := by
  intro h
  have := (posF_bounds k).1
  simp [posF,h] at this
theorem G_ne (k : ℕ) : G k≠0 := by
  intro h
  have := (posG_bounds k).1
  simp [posG,h] at this

end Profile
