import Density
import Short
import Long

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem critical_split (n L : ℕ) :
    prob (n := n) Critical ≤ prob (n := n) (Short L) + prob (n := n) (Long L) := by
  unfold prob
  rw [← avg_add]
  apply avg_le
  intro w
  by_cases g : Critical w
  · obtain ⟨k,hk,e,f⟩ := witness g
    rcases lt_or_ge k L with h|h
    · have s : Short L w := ⟨g.1,k,h,e.trans f.symm⟩
      rw [flag_true g,flag_true s]
      exact le_add_of_nonneg_right (flag_nonneg _)
    · have s : Long L w := ⟨g.1,k,h,hk.le,e⟩
      rw [flag_true g,flag_true s]
      exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_false g]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)

theorem scale_real {T : ℝ} (ht : 20000 ≤ T) :
    exp (-(T^120) * (1/2 * (1/T^115))) ≤ exp (-2*T^4) * (1/T^115) := by
  have h : 1 ≤ T := by linarith
  have h0 : 0 < T := by linarith
  rw [show -(T^120) * (1/2 * (1/T^115)) = -(T^5)/2 by field_simp]
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  have p := pow_le_pow_left₀ h0.le (show T ≤ exp T by linarith [add_one_le_exp T]) 115
  refine (mul_le_mul_of_nonneg_left p (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  have g : T ≤ T^4 := le_self_pow₀ h (by decide)
  have k : 20000*T^4 ≤ T^5 := by
    have u := mul_le_mul_of_nonneg_right ht (show 0 ≤ T^4 by positivity)
    exact u.trans (by rw [← pow_succ'])
  norm_num
  linarith

theorem scale_nat {T : ℕ} (ht : 20000 ≤ T) : T^120 * T^47 + T^47 ≤ T^168 := by
  rw [← pow_add,show (120:ℕ)+47=167 by decide]
  have h : 1 ≤ T := by omega
  have e : T^47 ≤ T^167 := Nat.pow_le_pow_right h (by decide)
  have g : 2*T^167 ≤ T^168 := by
    rw [show (168:ℕ)=167+1 by decide,pow_succ' T 167]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem numeric {T : ℕ} (ht : 20000 ≤ T) (fit : T^168 ≤ n) (hn : (n:ℝ) ≤ exp T) :
    prob (n := n) Critical ≤ 10/(T:ℝ)^21 * prob (n := n) Normal := by
  have h : (20000:ℝ) ≤ T := by exact_mod_cast ht
  have t : (1:ℝ) ≤ T := by linarith
  have tp : (0:ℝ) < T := by linarith
  have t0 : (0:ℕ) < T := by omega
  have hf := (scale_nat ht).trans fit
  have hl : T^47+T^47 ≤ n := by
    have e := Nat.mul_le_mul_right (T^47) (show 1 ≤ T^120 by exact Nat.one_le_pow _ _ t0)
    omega
  have hd := density n h hn
  have b : exp (-((T^120:ℕ):ℝ) * (1/2 * (1/(T:ℝ)^115))) ≤
      prob (n := n) Normal * (1/(T:ℝ)^115) := by
    rw [Nat.cast_pow]
    exact (scale_real h).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have sh := short_est hf hl b
  have r : (((T^47:ℕ):ℝ)) * (1/(T:ℝ)^21)^2 = (T:ℝ)^5 := by
    rw [Nat.cast_pow]
    field_simp
  have hg : 1 ≤ (((T^47:ℕ):ℝ)) * (1/(T:ℝ)^21)^2 := by
    rw [r]; exact one_le_pow₀ t
  have hp : exp (-((T^47:ℕ):ℝ) * (1/(T:ℝ)^21)^2) ≤ prob (n := n) Normal := by
    rw [neg_mul,r]
    refine le_trans (exp_le_exp.mpr ?_) hd
    have e := mul_le_mul_of_nonneg_right h (show 0 ≤ (T:ℝ)^4 by positivity)
    have d : (T:ℝ)*(T:ℝ)^4 ≤ (T:ℝ)^5 := by
      rw [← pow_succ']
    linarith
  have lg := long_est hl (by positivity) (by positivity) ((one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 21) t)).trans_eq (one_div_one)) hg hp
  refine (critical_split n (T^47)).trans ((add_le_add sh lg).trans ?_)
  rw [Nat.cast_pow]
  exact le_of_eq (by field_simp; ring)

end
end PN
