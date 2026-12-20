import Root

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

def w (a b c : ℕ) : ℝ := √((a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2)
def base : ℝ := √12
def loss : ℝ := base - 3
def gain (D : ℕ) : ℝ := w 2 D 2 - base
def crown (D : ℕ) : ℝ :=
  ((D-1).choose 2:ℝ)*w D 1 1 + ((D:ℝ)-1)*w D 2 1
def rate (n D : ℕ) : ℝ := crown D + ((n:ℝ)-D-1)*base + (gain D - loss)

theorem monoW {a b c d e f : ℕ} (u : a ≤ d) (v : b ≤ e) (t : c ≤ f) :
    w a b c ≤ w d e f := by
  unfold w
  apply Real.sqrt_le_sqrt
  gcongr

theorem baseBounds : 3.46 < base ∧ base < 3.47 := by
  unfold base
  constructor <;> norm_num [Real.sqrt_lt,Real.lt_sqrt]

theorem lossBounds : 0.46 < loss ∧ loss < 0.47 := by
  unfold loss
  constructor <;> linarith [baseBounds]

theorem gainBounds {D : ℕ} (h : 3 ≤ D) : 0.18 < gain D - loss := by
  have a : (4.12:ℝ) < w 2 3 2 := by norm_num [w,Real.lt_sqrt]
  unfold gain
  linarith [baseBounds,lossBounds,monoW (le_refl 2) h (le_refl 2)]

theorem leafPremium {D : ℕ} (h : 3 ≤ D) :
    base - loss + gain D ≤ w 2 D 1 := by
  have a : (3.7:ℝ) < w 2 3 1 := by norm_num [w,Real.lt_sqrt]
  have b : (4.1:ℝ) < w 2 3 2 := by norm_num [w,Real.lt_sqrt]
  have c : 7 < w 2 D 2 + w 2 D 1 := by
    linarith [monoW (le_refl 2) h (le_refl 1),monoW (le_refl 2) h (le_refl 2)]
  have f : w 2 D 2 ^ 2 - w 2 D 1 ^ 2 = 3 := by
    unfold w
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  unfold gain
  by_contra! u
  have z : 0.46 < w 2 D 2 - w 2 D 1 := by linarith [lossBounds]
  nlinarith [mul_lt_mul_of_pos_left c (by linarith : 0 < w 2 D 2 - w 2 D 1)]

theorem branchPay {d : ℕ} (h : 3 ≤ d) : 2 + loss ≤ w d 1 1 := by
  have a : (3:ℝ) < w 3 1 1 := by norm_num [w,Real.lt_sqrt]
  linarith [lossBounds,monoW h (le_refl 1) (le_refl 1)]

theorem choosePay (k : ℕ) : k - 1 ≤ k.choose 2 := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.choose_succ_succ k 1,Nat.choose_one_right]; omega

theorem tailBase : w 2 2 2 = base ∧ w 2 2 1 = base - loss := by
  unfold loss base w
  norm_num [show Real.sqrt 9 = 3 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]

end
end Spider
