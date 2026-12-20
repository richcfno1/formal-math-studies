import Full

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def P (a t x : ℝ) : ℝ :=
  ((32*a+2*t^2)*x^4 - x^6) - (64*a*t^2+t^4)*x^2 + 32*a*t^4

theorem polynomial (a x t : ℝ) : P a t x ≤ (32*a+t^2)^2 * (x-t)^2 := by
  have s : (32*a-x^2)*(x+t)^2 ≤ (32*a+t^2)^2 := by
    linarith [sq_nonneg (32*a+t^2-(x+t)^2/2),sq_nonneg ((x+t)^2),
      mul_nonneg (sq_nonneg (x-t)) (sq_nonneg (x+t))]
  unfold P
  linarith [mul_le_mul_of_nonneg_right s (sq_nonneg (x-t))]

theorem folded (a x t : ℝ) : P a t x ≤ (32*a+t^2)^2 * (|x|-|t|)^2 := by
  have h := polynomial a |x| |t|
  simp only [P,sq_abs,Even.pow_abs (show Even 4 by decide),
    Even.pow_abs (show Even 6 by decide)] at h
  exact h

theorem estimate (a t : ℝ) (h : 2≤a) :
    a*(32*a+t^2)^2 ≤ 128*((32*a+2*t^2)*(3*a^2-2*a)-(15*a^3-30*a^2+16*a)
        -(64*a*t^2+t^4)*a + 32*a*t^4) := by
  have v : 0≤a := by linarith
  have d : 2*a^2 ≤ 3*a^2-2*a := by nlinarith
  have g : 15*a^3-30*a^2+16*a ≤ 15*a^3 := by nlinarith
  have u : a*(32*a+t^2)^2 ≤ 128*((32*a+2*t^2)*(2*a^2)-15*a^3
        -(64*a*t^2+t^4)*a + 32*a*t^4) := by
    linarith [mul_nonneg v (sq_nonneg (a-t^2)),show 0≤a^3 by positivity,
      show 0≤a*t^4 by positivity]
  linarith [mul_le_mul_of_nonneg_left d (show 0≤32*a+2*t^2 by positivity)]

theorem lower (h : 2≤n) (t : ℝ) :
    n*(32*(n:ℝ)+t^2)^2 * Z n n ≤ 128*total n n (fun i => P n t (z n i)) := by
  unfold P
  rw [total_add,total_sub,total_sub,scale,scale,constant,← M,← M,← M,m2,m4,m6]
  linarith [mul_le_mul_of_nonneg_right (estimate n t (by exact_mod_cast h)) (zp n n).le]

theorem full_distance (h : 2≤n) (t : ℝ) :
    n*Z n n ≤ 128*total n n (fun i => (|z n i|-|t|)^2) := by
  have e := mono (m:=n) (n:=n) (fun i _ => folded n (z n i) t)
  rw [scale] at e
  have a : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  apply le_of_mul_le_mul_left _ (show 0<(32*(n:ℝ)+t^2)^2 by positivity)
  linarith [lower h t]

end
end Bins
