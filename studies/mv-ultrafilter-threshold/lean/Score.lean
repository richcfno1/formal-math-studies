import Doubling

/-! Five-level increasing score. The central level cannot absorb two ties. -/

noncomputable section
namespace MVRepair

def score (e t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 3 then 1 else
    if t < 3/2 then e else if 3/2 < t then 1-e else 1/2

variable {e a b t : ℝ}

theorem score_zero : score e 0 = 0 := by simp [score]

theorem score_tie : score e (3/2) = 1/2 := by norm_num [score]

theorem score_bottom (ha : 0 < a) (ht : a < 3/2) : score e a = e := by
  simp [score,ha.ne',show a ≠ 3 by linarith,ht]

theorem score_top (ha : 3/2 < a) (ht : a < 3) : score e a = 1-e := by
  simp [score,show a ≠ 0 by linarith,ht.ne,ha.not_gt,ha]

theorem score_flip (ha : 0 ≤ a) (ht : a ≤ 3) : score e (3-a) = 1 - score e a := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h]; norm_num [score]
  rcases ht.eq_or_lt with h|ht
  · rw [h]; norm_num [score]
  rcases lt_trichotomy a (3/2) with h|h|h
  · rw [score_bottom ha h,score_top (by linarith) (by linarith)]
  · rw [h,show (3:ℝ)-3/2=3/2 by norm_num,score_tie]; norm_num
  rw [score_top h ht,score_bottom (by linarith) (by linarith)]
  ring

theorem score_mid (hk : e ≤ 1/4) (ha : 0 < a) (ht : a < 3) :
    e ≤ score e a ∧ score e a ≤ 1-e := by
  rcases lt_trichotomy a (3/2) with h|h|h
  · rw [score_bottom ha h]; constructor <;> linarith
  · rw [h,score_tie]; constructor <;> linarith
  rw [score_top h ht]; constructor <;> linarith

theorem score_range (he : 0 ≤ e) (hk : e ≤ 1/4) (ha : 0 ≤ a) (ht : a ≤ 3) :
    0 ≤ score e a ∧ score e a ≤ 1 := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h,score_zero]; norm_num
  rcases ht.eq_or_lt with h|ht
  · rw [h]; norm_num [score]
  obtain ⟨hl,hr⟩ := score_mid hk ha ht
  constructor <;> linarith

theorem score_mono (he : 0 ≤ e) (hk : e ≤ 1/4) (ha : 0 ≤ a) (hb : b ≤ 3)
    (hab : a ≤ b) : score e a ≤ score e b := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h,score_zero]
    exact (score_range he hk (h.le.trans hab) hb).1
  rcases hb.eq_or_lt with h|hb
  · rw [h,show score e 3 = 1 by norm_num [score]]
    exact (score_range he hk ha.le (hab.trans h.le)).2
  rcases lt_trichotomy a (3/2) with h|h|h
  · rw [score_bottom ha h]
    exact (score_mid hk (ha.trans_le hab) hb).1
  · rw [h,score_tie]
    rcases hab.eq_or_lt with heq|hl
    · rw [← heq,h,score_tie]
    rw [score_top (by linarith : 3/2 < b) hb]
    linarith
  rw [score_top h (hab.trans_lt hb),score_top (h.trans_le hab) hb]

theorem score_lower (he : 0 ≤ e) (hk : e ≤ 1/4) (ha : 0 < a) (hb : 0 < b)
    (hat : a ≤ t) (hbt : b ≤ t) (ht : t ≤ 3)
    (hm : a = 3/2 → b = 3/2 → 3/2 < t) :
    -(1-3*e) ≤ score e t - min 1 (score e a + score e b) := by
  by_cases h : 3/2 < t
  · have hh : 1-e ≤ score e t := by
      rcases ht.eq_or_lt with h'|h'
      · rw [h',show score e 3 = 1 by norm_num [score]]; linarith
      rw [score_top h h']
    linarith [min_le_left (1:ℝ) (score e a + score e b)]
  have ht' := (score_mid hk (ha.trans_le hat) (by linarith : t < 3)).1
  have hm' := min_le_right (1:ℝ) (score e a + score e b)
  rcases (show a ≤ 3/2 by linarith).eq_or_lt with hx|hx <;>
    rcases (show b ≤ 3/2 by linarith).eq_or_lt with hy|hy
  · exact (h (hm hx hy)).elim
  · rw [hx,score_tie,score_bottom hb hy] at hm' ⊢
    rw [show t = 3/2 by linarith,score_tie]; linarith
  · rw [hy,score_tie,score_bottom ha hx] at hm' ⊢
    rw [show t = 3/2 by linarith,score_tie]; linarith
  rw [score_bottom ha hx,score_bottom hb hy] at hm' ⊢
  linarith

theorem score_upper (he : 0 ≤ e) (hk : e ≤ 1/4) (ha : 0 < a) (hb : 0 < b)
    (hat : a ≤ t) (hbt : b ≤ t) (ht : t ≤ 3) (ht' : t ≤ a+b) :
    score e t - min 1 (score e a + score e b) ≤ 1-3*e := by
  have h := (score_range he hk (ha.trans_le hat).le ht).2
  have hv : score e t - (1-3*e) ≤ score e a + score e b := by
    rcases ht.eq_or_lt with hh|hh
    · have hg := score_mono he hk (by linarith : 0 ≤ 3-a)
        (hbt.trans ht) (by linarith)
      rw [score_flip ha.le (hat.trans ht)] at hg
      linarith
    linarith only [(score_mid hk (ha.trans_le hat) hh).2,
      (score_mid hk ha (hat.trans_lt hh)).1,(score_mid hk hb (hbt.trans_lt hh)).1]
  linarith [le_min (by linarith : score e t - (1-3*e) ≤ 1) hv]

end MVRepair
