import Limit

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

theorem dilute {a : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ha : 1 < a) :
    a * arcsin (s/a) < arcsin s := by
  have hp : 0 < a := by linarith
  have he : 0 < 1 - 1/a := sub_pos.mpr ((div_lt_one hp).mpr ha)
  have h0 := arcsin_pos.mpr hs
  have h1 := arcsin_le_pi_div_two s
  have h := strictConcaveOn_sin_Icc.2
    (show arcsin s ∈ Set.Icc 0 π from ⟨h0.le,by linarith [pi_pos]⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩) h0.ne'
    (show 0 < 1/a by positivity) he (by ring)
  simp only [smul_eq_mul,sin_zero, mul_zero,add_zero,sin_arcsin (by linarith : -1 ≤ s) hs',
    one_div,inv_mul_eq_div] at h
  have hv : arcsin s / a ∈ Set.Icc (-(π / 2)) (π / 2) := by
    have hh : arcsin s / a ≤ arcsin s := div_le_self h0.le ha.le
    exact ⟨by have ht := div_pos h0 hp; linarith [pi_pos],hh.trans h1⟩
  have hm : s / a ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by have ht := div_pos hs hp; linarith, (div_le_self hs.le ha.le).trans hs'⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hp).mp ((arcsin_lt_iff_lt_sin hm hv).mpr h)

theorem zero_test_pos (hn : 3 ≤ n) (hs : 0 < s) (hs' : s ≤ 1) :
    0 < score n 0 s s := by
  have h := size_real hn
  have h1 : 1 < (n : ℝ)-1 := by linarith
  have he : level n (n-1) 0 s s = -(s/(n-1)) := by
    have h2 : 0 < (n : ℝ)-1 := by linarith
    unfold level
    field_simp
    ring
  simp only [score,value,Nat.cast_zero,he,arcsin_neg]
  linarith only [dilute hs hs' h1]

theorem two_test_neg (hn : 5 ≤ n) (hs : 0 < s) (hs' : s ≤ 1) :
    score n 2 s s < 0 := by
  have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < (n : ℝ)-3 := by linarith
  have he : level n (n-1) 2 s s = s/(n-3) := by
    have h2 : 0 < (n : ℝ)-3 := by linarith
    unfold level
    rw [show (n : ℝ)-1-2 = n-3 by ring]
    field_simp
    ring
  rw [score,value,Nat.cast_ofNat,he,tip,show s-2*s = -s by ring,arcsin_neg]
  linarith only [dilute hs hs' h1]

theorem half_test (hk : 2*k = n) (s : ℝ) : score n k s s = 0 := by
  have he : 2*(k : ℝ) = n := by exact_mod_cast hk
  have hv : level n (n-1) k s s = s := by simp [level,he]
  rw [score,value,hv,tip,show s-2*s = -s by ring,arcsin_neg,← he]
  ring

theorem cap_iff (hn : 3 ≤ n) (hs : 0 < s) (hs' : s ≤ 1) :
    Robust n s s 0 ↔ n ≤ 4 := by
  rw [robust_iff hn hs' hs.le le_rfl, abs_zero]
  constructor
  · intro h
    by_contra! h5
    exact (two_test_neg h5 hs hs').not_ge (h 2 (by omega))
  · intro h4 k hk
    have h : k = 0 ∨ k = 1 ∨ 2*k = n := by omega
    rcases h with rfl|rfl|h
    · exact (zero_test_pos hn hs hs').le
    · exact (symmetric_test hn s).ge
    · exact (half_test h s).ge

theorem large_loss (hn : 5 ≤ n) (hs : 0 < s) (hs' : s ≤ 1) {R : ℝ}
    (h : Threshold n s 0 R) : R < s := by
  have h3 : 3 ≤ n := by omega
  exact lt_of_not_ge fun hh => (by omega : ¬ n ≤ 4)
    ((cap_iff h3 hs hs').mp ((threshold_rule h3 hs' h hs.le).mpr hh))

theorem minimizer_nonzero (hn : 3 ≤ n) (hs : 0 < s) (hs' : s ≤ 1)
    {R : ℝ} (h : Threshold n s 0 R) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n ∧ score n k s R = 0 := by
  obtain ⟨ha,hb,he⟩ := h
  rw [abs_zero] at he
  obtain ⟨k,hk,hc⟩ := margin_attained n s R
  refine ⟨k,?_,hk,hc.symm.trans he⟩
  by_contra! h
  have hz : k = 0 := by omega
  subst k
  have hu := score_gain hn hk hs' ha hb le_rfl
  linarith only [hu,he,hc,zero_test_pos hn hs hs',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hb)]

end PhaseLock
