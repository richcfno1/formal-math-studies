import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Zero-based days. The purchase price is b+1 and the diagonal premium is b.
Only indices 0 through b matter in the finite game. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

/-- Expected number of offline days lost by acting on the purchase report. -/
structure Law (b : ℕ) (L : ℕ → ℕ → ℝ) : Prop where
  self : ∀ i ≤ b, L i i = 0
  pos : ∀ h ≤ b, ∀ i ≤ h, 0 ≤ L h i
  step : ∀ i k h : ℕ, i ≤ k → k ≤ h → h ≤ b → L h i - L k i ≤ (h : ℝ) - k

def mass (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x i

def entry (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (h i : ℕ) : ℝ :=
  if i ≤ h then (b : ℝ) + i - h + r * L h i else 0

def rhs (r : ℝ) (h : ℕ) : ℝ := (r - 1) * ((h : ℝ) + 1)

def row (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ range (b+1), entry b L r h i * x i

def col (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ h ∈ range (b+1), entry b L r h i * y h

def cost (b : ℕ) (r : ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ h ∈ range (b+1), rhs r h * y h

structure Pack (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ → ℝ) : Prop where
  pos : ∀ i ≤ b, 0 ≤ x i
  fits : ∀ h ≤ b, row b L r x h ≤ rhs r h

structure Cover (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (y : ℕ → ℝ) : Prop where
  pos : ∀ h ≤ b, 0 ≤ y h
  covers : ∀ i ≤ b, 1 ≤ col b L r y i

def Wins (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ x, Pack b L r x ∧ mass x (b+1) = 1

theorem mem_days {i b : ℕ} : i ∈ range (b+1) ↔ i ≤ b := by simp

theorem mass_succ (x : ℕ → ℝ) (i : ℕ) : mass x (i+1) = mass x i + x i :=
  sum_range_succ x i

theorem diag (l : Law b L) (hi : i ≤ b) (r : ℝ) : entry b L r i i = b := by
  simp [entry, l.self i hi]

theorem entry_pos (l : Law b L) (hr : 0 ≤ r) (hh : h ≤ b) (i : ℕ) :
    0 ≤ entry b L r h i := by
  unfold entry
  split
  · exact add_nonneg (sub_nonneg.mpr (le_trans (Nat.cast_le.mpr hh)
      (le_add_of_nonneg_right (Nat.cast_nonneg i)))) (mul_nonneg hr (l.pos h hh i ‹_›))
  · exact le_rfl

theorem entry_jump (l : Law b L) (hr : 0 ≤ r) {k : ℕ} (hik : i ≤ k)
    (hkh : k ≤ h) (hh : h ≤ b) :
    entry b L r h i - entry b L r k i ≤ (r-1) * ((h:ℝ)-k) := by
  rw [entry, ite_eq_left (hik.trans hkh), entry, ite_eq_left hik]
  linarith only [mul_le_mul_of_nonneg_left (l.step i k h hik hkh hh) hr]

theorem transpose_sum :
    (∑ h ∈ range (b+1), row b L r x h * y h) =
      ∑ i ∈ range (b+1), col b L r y i * x i := by
  simp only [row, col, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => mul_right_comm _ _ _

theorem dual_bound (hx : Pack b L r x) (hy : Cover b L r y) :
    mass x (b+1) ≤ cost b r y := by
  calc
    _ ≤ ∑ i ∈ range (b+1), col b L r y i * x i :=
      sum_le_sum fun i hi => le_mul_of_one_le_left (hx.pos i (mem_days.mp hi))
        (hy.covers i (mem_days.mp hi))
    _ = _ := transpose_sum.symm
    _ ≤ _ := sum_le_sum fun h hh =>
      mul_le_mul_of_nonneg_right (hx.fits h (mem_days.mp hh)) (hy.pos h (mem_days.mp hh))

theorem complementary (hx : Pack b L r x) (hy : Cover b L r y)
    (he : mass x (b+1) = cost b r y) :
    (∀ i ≤ b, 0 < x i → col b L r y i = 1) ∧
    (∀ h ≤ b, 0 < y h → row b L r x h = rhs r h) := by
  have hu (i : ℕ) (hi : i ∈ range (b+1)) :
      x i ≤ col b L r y i * x i :=
    le_mul_of_one_le_left (hx.pos i (mem_days.mp hi)) (hy.covers i (mem_days.mp hi))
  have hv (h : ℕ) (hh : h ∈ range (b+1)) :
      row b L r x h * y h ≤ rhs r h * y h :=
    mul_le_mul_of_nonneg_right (hx.fits h (mem_days.mp hh)) (hy.pos h (mem_days.mp hh))
  unfold mass cost at he
  have hu' := sum_le_sum hu
  have hv' := sum_le_sum hv
  rw [transpose_sum] at hv'
  have hu'' := (sum_eq_sum_iff_of_le hu).mp (le_antisymm hu' (hv'.trans he.ge))
  rw [← transpose_sum] at hu' hv'
  have hv'' := (sum_eq_sum_iff_of_le hv).mp (le_antisymm hv' (he.ge.trans hu'))
  constructor
  · intro i hi hpos
    apply mul_right_cancel₀ hpos.ne'
    rw [one_mul, ← hu'' i (mem_days.mpr hi)]
  · exact fun h hh hpos => mul_right_cancel₀ hpos.ne' (hv'' h (mem_days.mpr hh))

/-- Updating all coordinates synchronously makes the finite recursion explicit.
Each step fixes one further coordinate at the end. -/
def later (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ h ∈ range (b+1), if i < h then entry b L r h i * y h else 0

def round (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  max 0 ((1 - later b L r y i) / b)

def prices (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => round b L r (prices b L r n)

def price (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) := prices b L r (b+1)

def score (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) := cost b r (price b L r)

theorem round_agree (h : ∀ k, i < k → k ≤ b → x k = y k) :
    round b L r x i = round b L r y i := by
  have ha : later b L r x i = later b L r y i := by
    refine sum_congr rfl fun k hk => ?_
    split
    · rw [h k ‹_› (mem_days.mp hk)]
    · rfl
  rw [round, round, ha]

theorem prices_stable (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (n i : ℕ) (hi : i ≤ b) (hn : b < i + n) :
    prices b L r n i = prices b L r (n+1) i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    change round b L r (prices b L r n) i = round b L r (prices b L r (n+1)) i
    exact round_agree fun k hk hkb => ih k hkb (by omega)

theorem price_fixed (hi : i ≤ b) : price b L r i = round b L r (price b L r) i :=
  prices_stable _ _ _ _ _ hi (by omega)

theorem col_split (l : Law b L) (hi : i ≤ b) (r : ℝ) (y : ℕ → ℝ) :
    col b L r y i = (b:ℝ) * y i + later b L r y i := by
  rw [col, ← add_sum_erase _ _ (mem_days.mpr hi), diag l hi]
  unfold later
  rw [← add_sum_erase _ _ (mem_days.mpr hi), ite_eq_right (lt_irrefl i), zero_add]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hne := ne_of_mem_erase hk
  by_cases h : i < k
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, entry, ite_eq_right (by omega), zero_mul]

theorem fixed_character (l : Law b L) (hb : 0 < b) (hi : i ≤ b) :
    y i = round b L r y i ↔
      0 ≤ y i ∧ 1 ≤ col b L r y i ∧ (0 < y i → col b L r y i = 1) := by
  rw [col_split l hi, round]
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hn : 0 ≤ (1 - later b L r y i) / b ↔ later b L r y i ≤ 1 := by
    rw [le_div_iff₀ hp, zero_mul]; exact sub_nonneg
  constructor
  · intro he
    have hz : 0 ≤ y i := he.symm ▸ le_max_left _ _
    have ht : (1 - later b L r y i) / b ≤ y i := by
      exact (le_max_right _ _).trans_eq he.symm
    rw [div_le_iff₀ hp] at ht
    refine ⟨hz, by linarith, fun hy => ?_⟩
    have ha : 0 ≤ (1 - later b L r y i) / b := by
      by_contra! hf
      rw [max_eq_left hf.le] at he
      exact hy.ne' he
    rw [max_eq_right ha, eq_div_iff hp.ne'] at he
    linarith
  · rintro ⟨hz, hlo, he⟩
    apply le_antisymm _ (max_le hz ((div_le_iff₀ hp).mpr (by linarith)))
    rcases hz.eq_or_lt with h | h
    · exact h.ge.trans (le_max_left _ _)
    · exact ((le_div_iff₀ hp).mpr (by linarith only [he h])).trans (le_max_right _ _)

theorem price_cover (l : Law b L) (hb : 0 < b) (r : ℝ) :
    Cover b L r (price b L r) :=
  ⟨fun _ hi => ((fixed_character l hb hi).mp (price_fixed hi)).1,
   fun _ hi => ((fixed_character l hb hi).mp (price_fixed hi)).2.1⟩

theorem price_tight (l : Law b L) (hb : 0 < b) (hi : i ≤ b) (hp : 0 < price b L r i) :
    col b L r (price b L r) i = 1 :=
  ((fixed_character l hb hi).mp (price_fixed hi)).2.2 hp

theorem price_end (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) : price b L r b = 1 / (b:ℝ) := by
  rw [price_fixed le_rfl, round]
  have he : later b L r (price b L r) b = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [ite_eq_right (not_lt.mpr (mem_days.mp hk))]
  rw [he, sub_zero, max_eq_right (by positivity)]

theorem fixed_unique (he : ∀ i ≤ b, y i = round b L r y i) (hi : i ≤ b) :
    y i = price b L r i := by
  suffices H : ∀ n i, i ≤ b → b < i + n → y i = price b L r i from H (b+1) i hi (by omega)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro j hj hn
    rw [he _ hj, price_fixed hj]
    exact round_agree fun k hk hkb => ih k hkb (by omega)

theorem score_continuous (b : ℕ) (L : ℕ → ℕ → ℝ) : Continuous (score b L) := by
  have hc (n i : ℕ) : Continuous (fun r => prices b L r n i) := by
    induction n generalizing i with
    | zero => exact continuous_const
    | succ n ih =>
      simp only [prices, round, later]
      apply Continuous.max continuous_const
      apply Continuous.div_const
      apply Continuous.sub continuous_const
      refine continuous_finsetSum (f := fun h r =>
        if i < h then entry b L r h i * prices b L r n h else 0) (range (b+1)) ?_
      intro h _
      by_cases hh : i < h
      · simp only [ite_eq_left hh, entry, ite_eq_left hh.le]
        exact Continuous.mul
          (show Continuous (fun r : ℝ => (b:ℝ)+i-h+r*L h i) by fun_prop) (ih h)
      · simp only [ite_eq_right hh]
        exact continuous_const
  unfold score cost price
  refine continuous_finsetSum (f := fun h r => rhs r h * prices b L r (b+1) h)
    (range (b+1)) fun h _ => ?_
  exact Continuous.mul (show Continuous (fun r => rhs r h) by unfold rhs; fun_prop) (hc (b+1) h)

end Ski
