import Exceptional

noncomputable section
namespace Cera
open Finset Filter Topology

variable {E : ℕ → Prop} {P Q : ℤ} {U : Sequence}

theorem count_shift (E : ℕ → Prop) (N : ℕ) :
    (count E N:ℝ) ≤ ∑ i ∈ range (N+1), mark (E i) := by
  classical
  rw [sum_range_succ']
  apply le_add_of_le_of_nonneg _ (mark_nonneg _)
  unfold count mark
  rw [sum_boole]

theorem PowerBound.saving (h : PowerBound E) :
    ∃ t : ℕ, 0 < t ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, (count E N:ℝ)^(t+1) ≤ C * (N:ℝ)^t := by
  obtain ⟨b,hb,c,hc,he⟩ := h
  have hb' : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨u,hu⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(b:ℝ) by positivity)
    (show (3/4:ℝ) < 1 by norm_num)
  let t := u+1
  have hsmall : ((3/4:ℝ)^(t+1))*b ≤ 1 := by
    apply (le_div_iff₀ hb').mp
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show u ≤ t+1 by unfold t;omega)).trans hu.le
  refine ⟨t,by unfold t;omega,(2*c)^(t+1)*(b:ℝ)^2,by positivity,?_⟩
  apply eventually_atTop.mpr
  refine ⟨b,?_⟩
  intro N hN
  have hn : N ≠ 0 := by omega
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.log_pos hb hN).ne'
  have h₁ : b^(r+1) ≤ N := by
    rw [← Nat.succ_eq_add_one,← hr]
    exact Nat.pow_log_le_self _ hn
  have h₂ : (N:ℝ) ≤ (b:ℝ)^(r+2) := by
    have hx := Nat.lt_pow_succ_log_self hb N
    rw [hr] at hx
    exact_mod_cast hx.le
  have h₃ : (count E N:ℝ) ≤ 2*c*(3/4:ℝ)^r*N := by
    refine (count_shift E N).trans ((he r (N+1) (by omega)).trans ?_)
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left (show (N:ℝ)+1 ≤ 2*N by linarith)
      (show 0 ≤ c*(3/4:ℝ)^r by positivity)]
  have h₄ : ((3/4:ℝ)^r)^(t+1)*N ≤ (b:ℝ)^2 := by
    calc
      _ ≤ ((3/4:ℝ)^r)^(t+1)*(b:ℝ)^(r+2) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = ((3/4:ℝ)^(t+1)*b)^r*(b:ℝ)^2 := by
        rw [mul_pow,← pow_mul,← pow_mul,mul_comm r,pow_add (b:ℝ) r 2,mul_assoc]
      _ ≤ 1^r*(b:ℝ)^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity)
      _ = _ := by simp
  calc
    _ ≤ (2*c*(3/4:ℝ)^r*N)^(t+1) := pow_le_pow_left₀ (by positivity) h₃ _
    _ = (2*c)^(t+1)*(N:ℝ)^t*(((3/4:ℝ)^r)^(t+1)*N) := by
      rw [mul_pow,mul_pow,pow_succ (N:ℝ)];ring
    _ ≤ (2*c)^(t+1)*(N:ℝ)^t*(b:ℝ)^2 :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by ring

theorem power_saving (h : Regular P Q U) (L m : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop,
        (count (fun n => ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ ¬multiple U l m n) N:ℝ)^(t+1)
          ≤ C * (N:ℝ)^t :=
  (quantitative h L m).saving

end Cera
