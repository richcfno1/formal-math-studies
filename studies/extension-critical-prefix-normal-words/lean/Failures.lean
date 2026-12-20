import Contrast

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def Fault (s k : ℕ) (w : Word n) :=
  k ≤ s ∧ s+k ≤ n ∧ ones w 0 k < ones w s k

theorem heavy_zero {s k : ℕ} {w : Word n} (f : Fault s k w)
    {D : ℝ} (hd : 0 ≤ D) (hk : (k:ℝ) ≤ D^2) : W (bias D) w = 0 := by
  obtain ⟨hs,hn,lt⟩ := f
  have e : ∃ i ∈ seg n 0 k, w i = false := by
    by_contra! bad
    have all (i : Fin n) (hi : i ∈ seg n 0 k) : digit (w i) = 1 := by
      have := bad i hi
      cases eq : w i <;> simp_all [digit]
    have ge : ones w 0 k = k := by
      unfold ones
      rw [sum_congr rfl all]
      simp [seg_card (show 0+k ≤ n by omega)]
    have := ones_le w hn
    omega
  obtain ⟨i,hi,h⟩ := e
  apply prod_eq_zero (mem_univ i)
  simp [heavy hd hk hi,sign,h]

theorem fault_est (n s k : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    avg (fun w : Word n => W (bias (100*T)) w * flag (Fault s k w)) ≤ exp (-3*T^2) := by
  have hd : 0 ≤ 100*T := by positivity
  by_cases hh : k ≤ s ∧ s+k ≤ n ∧ (100*T)^2 < (k:ℝ)
  · obtain ⟨hs,hn,hk⟩ := hh
    refine le_trans (avg_le ?_) (weighted_bound hs hn ht hk)
    intro w
    apply mul_le_mul_of_nonneg_left _ (W_nonneg (tame hd) w)
    by_cases bad : Fault s k w
    · rw [flag_true bad,contrast_sign,one_le_exp_iff]
      apply mul_nonneg _ (by positivity)
      rw [signed_ones w hn,signed_ones w (show 0+k ≤ n by omega)]
      have l : (ones w 0 k:ℝ) < ones w s k := by exact_mod_cast bad.2.2
      linarith
    rw [flag_false bad]
    exact (exp_pos _).le
  rw [← avg_const (n := n) (exp (-3*T^2))]
  apply avg_le
  intro w
  by_cases f : Fault s k w
  · have hk := le_of_not_gt (fun e => hh ⟨f.1,f.2.1,e⟩)
    rw [heavy_zero f hd hk,zero_mul]
    exact (exp_pos _).le
  rw [flag_false f,mul_zero]
  exact (exp_pos _).le

theorem failure_est (n : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    avg (fun w : Word n => W (bias (100*T)) w * flag (¬Normal w)) ≤
      ((n:ℝ)+1)^2 * exp (-3*T^2) := by
  let R := range (n+1) ×ˢ range (n+1)
  let f (p : ℕ × ℕ) (w : Word n) := W (bias (100*T)) w * flag (Fault p.1 p.2 w)
  calc
    _ ≤ avg (fun w => ∑ p ∈ R, f p w) := by
      apply avg_le
      intro w
      have nn (p : ℕ × ℕ) (_ : p ∈ R) : 0 ≤ f p w :=
        mul_nonneg (W_nonneg (tame (by positivity)) _) (flag_nonneg _)
      by_cases h : Normal w
      · rw [flag_false (not_not_intro h),mul_zero]
        exact sum_nonneg nn
      have bad := mt separated.mpr h
      push Not at bad
      obtain ⟨s,k,hs,hn,hw⟩ := bad
      have mem : (s,k) ∈ R := by simp [R]; omega
      refine le_trans ?_ (single_le_sum nn mem)
      have u : Fault s k w := ⟨hs,hn,hw⟩
      simp [f,flag_true u,flag_true h]
    _ = ∑ p ∈ R, avg (f p) := avg_sum R f
    _ ≤ ∑ _p ∈ R, exp (-3*T^2) := sum_le_sum fun _ _ => fault_est _ _ _ ht
    _ = _ := by simp [R,pow_two]

end
end PN
