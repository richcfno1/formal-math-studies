import Lag
/-! A single bit suffices to realize every compatible pattern of forced,
optional and forbidden purchase days. The report either arrives immediately
or only after the break-even window. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

def Prob (q : ℕ → ℝ) := ∀ i, 0 ≤ q i ∧ q i ≤ 1

def lottery (b : ℕ) (q : ℕ → ℝ) (hq : Prob q) : Channel Bool where
  w := fun i a => if a then q i else 1 - q i
  lag := fun _ a => if a then 0 else b
  pos := by
    intro i a
    split
    · exact (hq i).1
    · exact sub_nonneg.mpr (hq i).2
  norm := by intro i; simp

variable {q : ℕ → ℝ}

theorem lottery_loss (hq : Prob q) (hh : h ≤ b) (hi : i ≤ h) :
    loss (lottery b q hq) h i = q i * ((h:ℝ) - i) := by
  simp [loss,lottery, report, min_eq_left (show (h:ℝ) ≤ i+b by
    exact_mod_cast (by omega : h ≤ i+b)), min_eq_right (Nat.cast_le (α := ℝ) |>.mpr hi)]

theorem lottery_entry (hq : Prob q) (hh : h ≤ b) (hi : i ≤ h) (r : ℝ) :
    entry b (loss (lottery b q hq)) r h i =
      b + (r*q i - 1)*((h:ℝ) - i) := by
  rw [entry,ite_eq_left hi,lottery_loss hq hh hi]
  ring

def dark (b : ℕ) := loss (fixedLag b)
def bright := loss (fixedLag 0)

theorem lottery_column (hq : Prob q) (b : ℕ) (r : ℝ) (y : ℕ → ℝ) (i : ℕ) :
    col b (loss (lottery b q hq)) r y i =
    col b (dark b) r y i + q i * (col b bright r y i - col b (dark b) r y i) := by
  rw [col,col,col,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  have hhb := mem_days.mp hh
  by_cases hi : i ≤ h
  · rw [lottery_entry hq hhb hi, entry, entry, ite_eq_left hi, ite_eq_left hi]
    unfold dark bright
    rw [silent_limit le_rfl hhb, fixed_loss, add_zero, min_eq_right hi]
    ring
  · simp [entry, hi]

/-- Even if all active prices after i are very sparse, the completely
hidden column at i is undercovered whenever the actual price is zero. -/
theorem dark_slack (l : Law b L) (hb : 0 < b) (hr : 0 ≤ r) (hi : i ≤ b)
    (hz : price b L r i = 0) : col b (dark b) r (price b L r) i < 1 := by
  obtain ⟨j,hj,hij,hp,hz'⟩ := first_active hb L r hi
  have hlt := hij.lt_of_ne (by intro e; subst j; exact hp.ne' hz)
  refine column_drop l hb hj hp (fun k hk hki => le_antisymm (hz' k hk hki)
    ((price_cover l hb r).pos k (hk.le.trans hj))) ?_
  intro k hk hjk
  rw [entry,entry,ite_eq_left (hij.trans hjk),ite_eq_left hjk,dark,silent_limit le_rfl hk]
  linarith only [(Nat.cast_lt (α := ℝ)).mpr hlt,mul_nonneg hr (l.pos k hk j hjk)]

theorem bright_excess (l : Law b L) (hb : 0 < b) (hr : 1 < r) (hi : i < b) :
    1 < col b bright r (price b L r) i := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h₀ := zero_le_one.trans hr.le
  have ht : (b:ℝ) < entry b bright r b i := by
    rw [entry,ite_eq_left hi.le,bright,fixed_loss,add_zero,min_eq_right hi.le]
    linarith only [mul_lt_mul_of_pos_right hr
      (sub_pos.mpr ((Nat.cast_lt (α := ℝ)).mpr hi))]
  apply lt_of_lt_of_le _ (single_le_sum (fun k hk =>
    mul_nonneg (entry_pos (channel_law (fixedLag 0) b) h₀ (mem_days.mp hk) i)
      ((price_cover l hb r).pos k (mem_days.mp hk))) (mem_days.mpr le_rfl))
  rw [price_end,← div_eq_mul_one_div,lt_div_iff₀ hp,one_mul]
  exact ht

open scoped Classical

def selector (A : ℕ → Prop) (i : ℕ) : ℝ := if A i then 0 else 1

theorem selector_prob (A : ℕ → Prop) : Prob (selector A) := by
  intro i
  unfold selector
  split <;> simp

def screen (b : ℕ) (A : ℕ → Prop) := lottery b (selector A) (selector_prob A)

theorem screen_forbidden {A : ℕ → Prop} (ha : A b) (hb : 0 < b)
    (hc : Critical b (loss (screen b A)) r) (hi : i ≤ b) (hn : ¬A i) :
    1 < col b (loss (screen b A)) r (price b (loss (screen b A)) r) i := by
  have hlt := hi.lt_of_ne (by intro e; subst i; exact hn ha)
  have ht := bright_excess (channel_law (screen b A) b) hb (critical_gt hc) hlt
  rw [screen,lottery_column,selector,ite_eq_right hn,one_mul,add_sub_cancel]
  exact ht

theorem screen_active {A : ℕ → Prop} (ha : A b) (hb : 0 < b)
    (hc : Critical b (loss (screen b A)) r) (hi : i ≤ b) :
    0 < price b (loss (screen b A)) r i ↔ A i := by
  have l := channel_law (screen b A) b
  constructor
  · intro hp
    by_contra hn
    exact (screen_forbidden ha hb hc hi hn).ne' (price_tight l hb hi hp)
  · intro h
    apply ((price_cover l hb r).pos i hi).lt_of_ne
    intro hz
    have hu := (price_cover l hb r).covers i hi
    have hv := dark_slack l hb (zero_le_one.trans hc.1) hi hz.symm
    rw [screen,lottery_column,selector,ite_eq_left h,zero_mul,add_zero] at hu
    exact hv.not_ge hu

end Ski
