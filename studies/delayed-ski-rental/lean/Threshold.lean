import Fill
/-! The dual score crosses one exactly once. A purchase on the final
break-even day gives the upper bracket. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

def limitRatio (b : ℕ) := 1 + (b:ℝ)/(b+1)

def Critical (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  1 ≤ r ∧ score b L r = 1

theorem limit_ge (b : ℕ) : 1 ≤ limitRatio b := by
  unfold limitRatio
  exact le_add_of_nonneg_right (by positivity)

theorem limit_rhs (b : ℕ) : rhs (limitRatio b) b = b := by
  unfold rhs limitRatio
  rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]

theorem limit_wins (l : Law b L) : Wins b L (limitRatio b) := by
  let x := fun i => if i = b then (1:ℝ) else 0
  refine ⟨x, ⟨fun i _ => by unfold x; split <;> simp, ?_⟩, by simp [mass, x]⟩
  intro h hh
  have he : row b L (limitRatio b) x h = entry b L (limitRatio b) h b := by
    simp [row, x]
  rw [he]
  rcases hh.eq_or_lt with h₁ | h₂
  · subst h
    rw [diag l le_rfl, limit_rhs]
  · rw [entry, ite_eq_right (not_le.mpr h₂), rhs]
    exact mul_nonneg (sub_nonneg.mpr (limit_ge b)) (by positivity)

theorem score_one (b : ℕ) (L : ℕ → ℕ → ℝ) : score b L 1 = 0 := by
  simp [score, cost, rhs]

theorem critical_gt (hc : Critical b L r) : 1 < r := by
  refine hc.1.lt_of_ne ?_
  intro he
  subst r
  exact zero_ne_one ((score_one b L).symm.trans hc.2)

theorem critical_exists (l : Law b L) (hb : 0 < b) :
    ∃ r, Critical b L r ∧ r ≤ limitRatio b := by
  have hu := (wins_iff l hb (limit_ge b)).mp (limit_wins l)
  have hl : score b L 1 ≤ 1 := by rw [score_one]; exact zero_le_one
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (limit_ge b)
    (score_continuous b L).continuousOn (show (1:ℝ) ∈ _ from ⟨hl, hu⟩)
  exact ⟨r, ⟨hr.1, he⟩, hr.2⟩

theorem step_ratio (l : Law b L) (hrs : r ≤ s) (hh : h ≤ b) (i : ℕ) :
    entry b L s h i - entry b L r h i ≤ (s-r)*h := by
  by_cases hi : i ≤ h
  · rw [entry, entry, ite_eq_left hi, ite_eq_left hi]
    have hle := l.step i i h le_rfl hi hh
    rw [l.self i (hi.trans hh), sub_zero] at hle
    have h₁ := hle.trans (sub_le_self _ (Nat.cast_nonneg i))
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hrs)]
  · rw [entry, entry, ite_eq_right hi, ite_eq_right hi, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr hrs) (Nat.cast_nonneg h)

theorem row_strict (l : Law b L) (hrs : r < s) (hx : Pack b L r x)
    (hm : mass x (b+1) = 1) (hh : h ≤ b) : row b L s x h < rhs s h := by
  have hl : row b L s x h - row b L r x h ≤ (s-r)*h * mass x (b+1) := by
    rw [row, row, ← sum_sub_distrib, mass, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (step_ratio l hrs.le hh i) (hx.pos _ (mem_days.mp hi))
  have hu := hx.fits h hh
  unfold rhs at *
  rw [hm, mul_one] at hl
  linarith only [hl, hu, hrs]

theorem strict_above (l : Law b L) (hb : 0 < b) (w : Wins b L r) (hrs : r < s) :
    1 < score b L s := by
  obtain ⟨x, hx, hm⟩ := w
  have hp := price_cover l hb s
  have hh : Pack b L s x := ⟨hx.pos, fun _ h => (row_strict l hrs hx hm h).le⟩
  have hu := hm.ge.trans (dual_bound hh hp)
  refine hu.lt_of_ne ?_
  intro he
  have ht := (complementary hh hp (hm.trans he)).2 b le_rfl
    (by rw [price_end]; exact one_div_pos.mpr (Nat.cast_pos.mpr hb))
  exact (row_strict l hrs hx hm le_rfl).ne ht

theorem critical_wins (l : Law b L) (hb : 0 < b) (hc : Critical b L r) :
    Wins b L r := (wins_iff l hb hc.1).mpr hc.2.ge

theorem threshold (l : Law b L) (hb : 0 < b) (hc : Critical b L r) (hs : 1 ≤ s) :
    Wins b L s ↔ r ≤ s := by
  constructor
  · intro hw
    by_contra! h
    exact (strict_above l hb hw h).ne hc.2.symm
  · intro h
    rcases h.eq_or_lt with h | h
    · subst s; exact critical_wins l hb hc
    · exact (wins_iff l hb hs).mpr (strict_above l hb (critical_wins l hb hc) h).le

theorem critical_unique (l : Law b L) (hb : 0 < b) (hr : Critical b L r)
    (hs : Critical b L s) : r = s :=
  le_antisymm ((threshold l hb hr hs.1).mp (critical_wins l hb hs))
    ((threshold l hb hs hr.1).mp (critical_wins l hb hr))

theorem critical_policy (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    {A : ℕ → ℝ} (ha : Profile b L r A) :
    Pack b L r (fill b L r A) ∧ mass (fill b L r A) (b+1) = 1 :=
  ⟨fill_pack l hb hc.1 ha, by rw [fill_mass l hb hc.1 ha, hc.2, min_self]⟩

/-- One dual certificate works simultaneously against every law at a failed ratio. -/
theorem witness (l : Law b L) (hb : 0 < b) (hm : mass x (b+1) = 1)
    (hn : ∀ i ≤ b, 0 ≤ x i) (hfail : score b L r < 1) :
    ∃ h ≤ b, 0 < price b L r h ∧ rhs r h < row b L r x h := by
  let y := price b L r
  have hy := price_cover l hb r
  have he : (∑ h ∈ range (b+1), rhs r h * y h) <
      ∑ h ∈ range (b+1), row b L r x h * y h := by
    rw [transpose_sum]
    apply hfail.trans_le
    rw [← hm]
    exact sum_le_sum fun i hi => le_mul_of_one_le_left (hn i (mem_days.mp hi))
      (hy.covers i (mem_days.mp hi))
  obtain ⟨h, hh, ht⟩ := exists_lt_of_sum_lt he
  have hpos : 0 < y h := (hy.pos _ (mem_days.mp hh)).lt_of_ne fun e => by
    rw [← show 0 = y h from e, mul_zero, mul_zero] at ht
    exact lt_irrefl _ ht
  exact ⟨h, mem_days.mp hh, hpos, (mul_lt_mul_iff_left₀ hpos).mp ht⟩

end Ski
