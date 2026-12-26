import Synthesis
/-! Prescribed purchase calendars. Even with unrestricted lags there is a
sharp lower bound depending only on the lengths of the calendar gaps.
A deterministic report policy attains it. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

open scoped Classical
variable {A : ℕ → Prop}

def Allowed (b : ℕ) (A : ℕ → Prop) (x : ℕ → ℝ) : Prop :=
  ∀ i ≤ b, 0 < x i → A i

/-- For i on the calendar, this is the length of the gap ending at i.
The starting point before the first allowed day is day -1. -/
def spanDays (A : ℕ → Prop) : ℕ → ℝ
  | 0 => 1
  | i+1 => if A i then 1 else spanDays A i + 1

def factor (b : ℕ) (A : ℕ → Prop) (i : ℕ) :=
  if A i then 1 + spanDays A i / (b:ℝ) else 1

def gapProduct (b : ℕ) (A : ℕ → Prop) :=
  ∏ i ∈ range (b+1), factor b A i

theorem screened_zero (hh : h ≤ b) (hi : i ≤ h) (ha : A i) :
    loss (screen b A) h i = 0 := by
  rw [screen,lottery_loss _ hh hi,selector,ite_eq_left ha,zero_mul]

theorem screened_pack (l : Law b L) (hr : 0 ≤ r) (hx : Pack b L r x)
    (ha : Allowed b A x) : Pack b (loss (screen b A)) r x := by
  refine ⟨hx.pos, fun h hh => le_trans ?_ (hx.fits h hh)⟩
  unfold row
  refine sum_le_sum fun i hi => ?_
  have h₀ := hx.pos i (mem_days.mp hi)
  rcases h₀.eq_or_lt with he | hp
  · rw [← he,mul_zero,mul_zero]
  · apply mul_le_mul_of_nonneg_right _ h₀
    rw [entry,entry]
    split
    · rename_i hih
      rw [screened_zero hh hih (ha _ (mem_days.mp hi) hp),mul_zero,add_zero]
      exact le_add_of_nonneg_right (mul_nonneg hr (l.pos h hh i hih))
    · exact le_rfl

theorem screened_step (hh : h+1 ≤ b) (hx : Pack b (loss (screen b A)) r x)
    (ha : Allowed b A x) :
    prior b (loss (screen b A)) r x (h+1) =
      row b (loss (screen b A)) r x h - mass x (h+1) := by
  rw [prior,row_prefix (by omega : h ≤ b),mass,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hih := mem_days.mp hi
  have hib : i ≤ b := by omega
  rcases (hx.pos i hib).eq_or_lt with he | hp
  · rw [← he,mul_zero,mul_zero,sub_zero]
  · have hai := ha i hib hp
    rw [entry,entry,ite_eq_left (mem_range.mp hi).le,ite_eq_left hih,
      screened_zero hh (mem_range.mp hi).le hai,screened_zero (by omega : h ≤ b) hih hai]
    push_cast
    ring

theorem screened_free (ha : A b) (hb : 0 < b)
    (hc : Critical b (loss (screen b A)) r)
    (hx : Pack b (loss (screen b A)) r x) (hm : mass x (b+1) = 1)
    (hs : Allowed b A x) (hi : i ≤ b) :
    free b (loss (screen b A)) r x i = spanDays A i * (r-1+mass x i) := by
  have l := channel_law (screen b A) b
  induction i with
  | zero => simp [free,rhs,prior,spanDays,mass]
  | succ i ih =>
    have hi' : i ≤ b := by omega
    rw [free,screened_step hi hx hs,spanDays]
    split
    · rename_i h
      have ht := (complementary hx (price_cover l hb r) (hm.trans hc.2.symm)).2
        i hi' ((screen_active ha hb hc hi').mpr h)
      rw [ht,rhs,rhs]
      push_cast
      ring
    · rename_i h
      have hz := le_antisymm (not_lt.mp (mt (hs i hi') h)) (hx.pos i hi')
      rw [row_split l hi',hz,mass_succ,hz,rhs]
      have he := ih hi'
      rw [free,rhs] at he
      push_cast
      linarith only [he]

theorem calendar_product (ha : A b) (hb : 0 < b)
    (hc : Critical b (loss (screen b A)) r) :
    r = (r-1)*gapProduct b A := by
  have l := channel_law (screen b A) b
  obtain ⟨x,hx,hm⟩ := critical_wins l hb hc
  have ht := complementary hx (price_cover l hb r) (hm.trans hc.2.symm)
  have hs : Allowed b A x := by
    intro i hi h
    by_contra hn
    exact (screen_forbidden ha hb hc hi hn).ne' (ht.1 i hi h)
  have hv (n : ℕ) (hn : n ≤ b+1) :
      r-1+mass x n = (r-1) * ∏ i ∈ range n, factor b A i := by
    induction n with
    | zero => simp [mass]
    | succ i ih =>
      have hi : i ≤ b := by omega
      rw [prod_range_succ, ← mul_assoc, ← ih (by omega), mass_succ, factor]
      split
      · rename_i h
        have he := screened_free ha hb hc hx hm hs hi
        rw [free, ← ht.2 i hi ((screen_active ha hb hc hi).mpr h),row_split l hi,
          add_sub_cancel_left] at he
        have hp : (0:ℝ) < b := by exact_mod_cast hb
        field_simp
        linarith only [he]
      · rename_i h
        have hz := le_antisymm (not_lt.mp (mt (hs i hi) h)) (hx.pos i hi)
        rw [hz,add_zero,mul_one]
  have he := hv _ le_rfl
  rw [hm,sub_add_cancel] at he
  exact he

theorem calendar_ratio (ha : A b) (hb : 0 < b)
    (hc : Critical b (loss (screen b A)) r) :
    1 < gapProduct b A ∧ r = gapProduct b A / (gapProduct b A - 1) := by
  have he := calendar_product ha hb hc
  have hp := sub_pos.mpr (critical_gt hc)
  have hu : 1 < gapProduct b A :=
    (mul_lt_mul_iff_right₀ hp).mp (by linarith only [he])
  exact ⟨hu,(eq_div_iff (sub_pos.mpr hu).ne').mpr (by linarith only [he])⟩

variable {α : Type*} [Fintype α] {c : Channel α} {p : ℕ → ℝ}

theorem calendar_lower (ha : A b) (hb : 0 < b)
    (hw : Robust c b s p) (hs : Allowed b A p) :
    gapProduct b A / (gapProduct b A - 1) ≤ s := by
  obtain ⟨r,hc,_⟩ := critical_exists (channel_law (screen b A) b) hb
  have ht : Allowed b A (compress b p) := by
    intro i hi h
    rcases hi.eq_or_lt with e | hlt
    · exact e.symm ▸ ha
    · rw [compress,ite_eq_left hlt] at h
      exact hs i hi h
  rw [← (calendar_ratio ha hb hc).2]
  have hr := robust_ge_one hw
  exact (threshold (channel_law (screen b A) b) hb hc hr).mp
    ⟨_,screened_pack (channel_law c b) (zero_le_one.trans hr) (robust_pack hw) ht,
      compress_mass b p⟩

theorem calendar_attained (ha : A b) (hb : 0 < b) :
    ∃ p, Robust (screen b A) b (gapProduct b A / (gapProduct b A - 1)) p ∧
      ∀ i ≤ b, 0 < p i ↔ A i := by
  have l := channel_law (screen b A) b
  obtain ⟨r,hc,_⟩ := critical_exists l hb
  rw [← (calendar_ratio ha hb hc).2]
  obtain ⟨x,hx,hm⟩ := critical_wins l hb hc
  have ht := complementary hx (price_cover l hb r) (hm.trans hc.2.symm)
  refine ⟨_,robust_cap hc.1 hx hm,fun i hi => ?_⟩
  rw [cap,ite_eq_left hi]
  constructor
  · intro h
    by_contra hn
    exact (screen_forbidden ha hb hc hi hn).ne' (ht.1 i hi h)
  · intro h
    exact tight_mass l hb hc hx hm hi (ht.2 i hi ((screen_active ha hb hc hi).mpr h))

theorem strict_calendar (hb : 0 < b) {D : ℕ → Prop} (ha : A b) (hd : D b)
    (hsub : ∀ i ≤ b, D i → A i) (hi : i ≤ b) (hiA : A i) (hiD : ¬ D i) :
    gapProduct b A / (gapProduct b A - 1) < gapProduct b D / (gapProduct b D - 1) := by
  obtain ⟨r,hr,_⟩ := critical_exists (channel_law (screen b A) b) hb
  obtain ⟨s,hs,_⟩ := critical_exists (channel_law (screen b D) b) hb
  rw [← (calendar_ratio ha hb hr).2,← (calendar_ratio hd hb hs).2]
  have l := channel_law (screen b D) b
  have m := channel_law (screen b A) b
  have ht : Slower b (loss (screen b A)) (loss (screen b D)) := by
    intro h hh j hj
    by_cases hja : A j
    · rw [screened_zero hh hj hja]
      exact l.pos h hh j hj
    · have hjd := mt (hsub j (hj.trans hh)) hja
      rw [screen,screen,lottery_loss _ hh hj,lottery_loss _ hh hj,selector,selector,
        ite_eq_right hja,ite_eq_right hjd]
  refine (value_mono l m hb hs hr ht).lt_of_ne ?_
  intro e
  subst s
  have hy := (flat_iff l m hb hs hr ht).mp rfl
  have he := dual_unique m hb hr hy hs.2 hi
  exact hiD ((screen_active hd hb hs hi).mp
    ((screen_active ha hb hr hi).mpr hiA |>.trans_eq he.symm))

end Ski
