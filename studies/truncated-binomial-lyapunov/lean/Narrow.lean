import Tail

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

theorem increment (a : 1≤B) (b : 0≤x) :
    2*(B-1)*((x+1)^4-x^4) ≤ x^4+(32*B)^4 := by
  have l : 1≤32*B := by linarith
  by_cases h : x≤32*B
  · have f : (x+1)^4-x^4 ≤ 15*(32*B)^3 := by
      have j := pow_le_pow_left₀ b h 3
      have u := pow_le_pow_left₀ b h 2
      have w := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) l 2
      have d := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) l 3
      have e : (32*B)^2 ≤ (32*B)^3 := by nlinarith
      linarith [show 32*B≤(32*B)^2 by nlinarith]
    linarith [mul_le_mul_of_nonneg_left f (show 0≤2*(B-1) by linarith),show 0≤x^4 by positivity,
      show 0≤(32*B)^3 by positivity, show 0≤(32*B)^4 by positivity]
  have f : (x+1)^4-x^4 ≤ 15*x^3 := by
    have r : 1≤x := by linarith
    have g : x≤x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right g b]
  have u := mul_le_mul_of_nonneg_left f (show 0≤2*(B-1) by linarith)
  linarith [mul_le_mul_of_nonneg_right (show 30*(B-1)≤x by linarith) (show 0≤x^3 by positivity),
    show 0≤(32*B)^4 by positivity]

theorem narrow_fourth (h : Narrow B n m) : Q n m ≤ 16*(32*B)^4 := by
  have e := mono (n:=n) (m:=m) (fun i u =>
    increment h.1 (show 0≤(m:ℝ)-i by exact sub_nonneg.mpr (by exact_mod_cast u)))
  rw [scale,total_sub,total_add,constant] at e
  have r := shift n m m
  have s (i : ℕ) : ((i:ℝ)-m)^4=((m:ℝ)-i)^4 := by ring
  simp_rw [s] at r
  apply le_of_mul_le_mul_right _ (zp n m)
  linarith [shift_weight h]

theorem last_ratio {C : ℝ} (h : m+1≤n) (v : (n:ℝ)≤C*((m:ℝ)+1)) :
    w n (m+1) ≤ C*w n m := by
  apply le_of_mul_le_mul_right _ (show 0<(m:ℝ)+1 by positivity)
  rw [adjacent h]
  linarith [mul_le_mul_of_nonneg_left (show (n:ℝ)-m ≤ C*(m+1) by linarith) (wn n m)]

theorem entry (h : i≤m) (n : ℕ) : w n i * ((i:ℝ)-mean n m)^2 ≤ V n m * Z n m := by
  rw [tv,total]
  exact single_le_sum (f:=fun j => w n j*((j:ℝ)-mean n m)^2)
    (fun j _ => mul_nonneg (wn n j) (sq_nonneg _)) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem narrow_variance {C : ℝ} (h : Narrow B n m) (a : 1≤C) (u : 1≤m)
    (b : (n:ℝ)≤C*m) : 1≤4*B*C*V n m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.cast_succ] at b
    have s := last_ratio h.2.1 b
    have r := entry (le_refl (m+1)) n
    have t := entry (show m≤m+1 by omega) n
    rw [Nat.cast_add,Nat.cast_one] at r
    have v : 0≤V n (m+1) := mn _ _ _
    have b := mul_nonneg v (zp n (m+1)).le
    have d : w n (m+1) ≤ 4*C*(V n (m+1)*Z n (m+1)) := by
      have g := mul_le_mul_of_nonneg_left t (show 0≤C by linarith)
      have f := mul_le_mul_of_nonneg_right s (sq_nonneg ((m:ℝ)-mean n (m+1)))
      have q := mul_nonneg (wn n (m+1)) (sq_nonneg (2*((m:ℝ)-mean n (m+1))+1))
      linarith [mul_le_mul_of_nonneg_right a b]
    apply le_of_mul_le_mul_right _ (zp n (m+1))
    linarith [narrow_mass h,mul_le_mul_of_nonneg_left d (show 0≤B by linarith [h.1])]

end
end Bins
