import Mean
import Mathlib.Data.Nat.Choose.Sum

open Finset
namespace Zigzag
noncomputable section

def sigma (n : ℕ) := (Real.sqrt n)⁻¹
def Z (n : ℕ) (x : ℝ) := Real.sqrt n / 2 * (x-q)

def centered (n m : ℕ) (f : Fn) : Fn := fun x y z => Z n x ^ m * f x y z
def M (n m : ℕ) (f : Fn) := E n (centered n m f)
def tilted (h : Fn) : Fn := fun x y z => up x y z * h (x+4*y) y z
def factor (n m j : ℕ) : ℝ := (2*sigma n)^(m-1-j) * m.choose j

def residual (n m : ℕ) (h d : Fn) : Fn := fun x y z =>
  sigma n / 2 * centered n m (T (fun _ _ _ => 0) h d) x y z +
  ∑ j ∈ range m, factor n m j * centered n j (tilted h) x y z

theorem avg_add (n : ℕ) (f g : Fn) :
    E n (fun x y z => f x y z + g x y z) = E n f + E n g := by
  simp only [E,avg,mul_add,sum_add_distrib,add_div]

theorem avg_mul (n : ℕ) (a : ℝ) (f : Fn) :
    E n (fun x y z => a * f x y z) = a * E n f := by
  simp only [E,avg,mul_left_comm (W n _) a,← mul_sum,mul_div_assoc]

theorem avg_sum (n m : ℕ) (f : ℕ → Fn) :
    E n (fun x y z => ∑ j ∈ range m, f j x y z) = ∑ j ∈ range m, E n (f j) := by
  induction m with
  | zero => simp [E,avg]
  | succ m ih =>
    rw [sum_range_succ,← ih,← avg_add]
    simp_rw [sum_range_succ]

theorem residual_avg (n m : ℕ) (h d : Fn) :
    E n (residual n m h d) =
      sigma n / 2 * M n m (T (fun _ _ _ => 0) h d) +
      ∑ j ∈ range m, factor n m j * M n j (tilted h) := by
  unfold residual M
  rw [avg_add,avg_mul,avg_sum]
  simp_rw [avg_mul]

theorem sigma_mul {n : ℕ} (hn : 5 ≤ n) : Real.sqrt n / 2 * (2*sigma n) = 1 := by
  have h : Real.sqrt n ≠ 0 := by positivity
  unfold sigma
  field_simp

theorem scale {n : ℕ} (hn : 5 ≤ n) : Real.sqrt n * t n = sigma n := by
  have h : (n:ℝ) ≠ 0 := by positivity
  have h' : Real.sqrt n ≠ 0 := by positivity
  unfold sigma t
  field_simp
  exact Real.sq_sqrt (by positivity)

theorem Z_shift {n : ℕ} (hn : 5 ≤ n) (x : ℝ) : Z n (x+4*t n) = Z n x + 2*sigma n := by
  unfold Z
  rw [← scale hn]
  ring

theorem bin_shift (n m : ℕ) (v : ℝ) :
    (v+2*sigma n)^m =
      v^m + 2*sigma n * ∑ j ∈ range m, factor n m j * v^j := by
  rw [add_pow,sum_range_succ,add_comm (v^m),mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show m-j = m-1-j+1 by omega,pow_succ,factor]
    ring
  · simp

end
end Zigzag
