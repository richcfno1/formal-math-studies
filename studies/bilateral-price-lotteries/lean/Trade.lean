import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A posted-price lottery with m ordered slots. Actual prices occupy
positions 1 through m. Positions 0 and m+1 are sentinel values. The
cumulative masses q occupy positions 0 through m. Ties are accepted. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}

structure Grid (m : ℕ) (x : ℕ → ℝ) : Prop where
  zero : x 0 = 0
  one : x m = 1
  mono : ∀ {i j}, i ≤ j → j ≤ m → x i ≤ x j

theorem Grid.nonneg (h : Grid m q) (hi : i ≤ m) : 0 ≤ q i :=
  h.zero ▸ h.mono (Nat.zero_le _) hi

theorem Grid.le_one (h : Grid m q) (hi : i ≤ m) : q i ≤ 1 :=
  (h.mono hi le_rfl).trans_eq h.one

theorem Grid.pos (h : Grid m q) : 0 < m := by
  by_contra! h0
  exact zero_ne_one (h.zero.symm.trans ((congrArg q (by omega : 0 = m)).trans h.one))

def accepted (m : ℕ) (p : ℕ → ℝ) (c v : ℝ) : Finset ℕ :=
  (range m).filter fun i => c ≤ p (i+1) ∧ p (i+1) ≤ v

def probability (m : ℕ) (p q : ℕ → ℝ) (c v : ℝ) : ℝ :=
  ∑ i ∈ accepted m p c v, (q (i+1) - q i)

def Cap (m : ℕ) (p q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ c v : ℝ, 0 ≤ c → c ≤ v → v ≤ 1 → (v-c) * (1-probability m p q c v) ≤ R

def miss (q : ℕ → ℝ) (i j : ℕ) : ℝ := 1 - q (j-1) + q i

def Cuts (m : ℕ) (p q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ i j, i < j → j ≤ m+1 → (p j - p i) * miss q i j ≤ R

theorem Grid.bounds (h : Grid m q) (hij : i < j) (hj : j ≤ m+1) :
    0 ≤ miss q i j ∧ miss q i j ≤ 1 := by
  unfold miss
  constructor
  · exact add_nonneg (sub_nonneg.mpr (h.le_one (by omega))) (h.nonneg (by omega))
  linarith [h.mono (show i ≤ j-1 by omega) (by omega)]

theorem mass (h : Grid m q) :
    (∀ i < m, 0 ≤ q (i+1) - q i) ∧ ∑ i ∈ range m, (q (i+1) - q i) = 1 := by
  refine ⟨fun i hi => sub_nonneg.mpr (h.mono (Nat.le_succ i) hi),?_⟩
  rw [sum_range_sub, h.zero, h.one, sub_zero]

theorem Cap.nonneg (h : Cap m p q R) : 0 ≤ R := by
  simpa using h 0 0 le_rfl le_rfl zero_le_one

theorem Cap.cuts (h : Cap m p q R) (hp : Grid (m+1) p) (hq : Grid m q) : Cuts m p q R := by
  intro i j hij hj
  by_contra! he
  let δ := ((p j - p i) * miss q i j - R)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr he) (by norm_num)
  have hle := (hq.bounds hij hj).2
  have hspan : 2*δ ≤ p j - p i := by
    unfold δ
    linarith only [h.nonneg, hδ, he, mul_le_of_le_one_right
      (sub_nonneg.mpr (hp.mono hij.le hj)) hle]
  have hc := h (p i + δ) (p j - δ) (add_nonneg (hp.nonneg (by omega)) hδ.le)
    (by linarith) ((sub_le_self _ hδ.le).trans (hp.le_one hj))
  have hs : accepted m p (p i + δ) (p j - δ) ⊆ Ico i (j-1) := by
    intro l hl
    obtain ⟨hl,h1,h2⟩ := mem_filter.mp hl
    rw [mem_range] at hl
    rw [mem_Ico]
    constructor
    · by_contra! hli
      linarith [hp.mono (show l+1 ≤ i by omega) (by omega)]
    by_contra! hlj
    linarith [hp.mono (show j ≤ l+1 by omega) (by omega)]
  have ht : miss q i j ≤ 1 - probability m p q (p i + δ) (p j - δ) := by
    have ha := sum_le_sum_of_subset_of_nonneg (f := fun t => q (t+1) - q t) hs
      (fun l hl _ => (mass hq).1 l (by have := (mem_Ico.mp hl).2; omega))
    rw [sum_Ico_sub q (by omega)] at ha
    unfold miss probability
    linarith
  have hr := (mul_le_mul_of_nonneg_left ht
    (by linarith : 0 ≤ p j - δ - (p i + δ))).trans hc
  have ht' := mul_le_of_le_one_right hδ.le hle
  unfold δ at hr ht' hδ
  linarith

theorem bracket (hp : Grid (m+1) p) {c v : ℝ} (hc : 0 ≤ c) (hv : v ≤ 1) :
    ∃ i j, i < j ∧ j ≤ m+1 ∧ p i ≤ c ∧ v ≤ p j ∧ Ico i (j-1) ⊆ accepted m p c v := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image ((range (m+1)).filter (fun t => p t ≤ c)) id
    ⟨0, mem_filter.mpr ⟨by simp, hp.zero.trans_le hc⟩⟩
  obtain ⟨hi,hci⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  obtain ⟨j,hj,hmin⟩ := exists_min_image ((Ioc i (m+1)).filter (fun t => v ≤ p t)) id
    ⟨m+1, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi,le_rfl⟩,hv.trans_eq hp.one.symm⟩⟩
  obtain ⟨hj,hvj⟩ := mem_filter.mp hj
  obtain ⟨hij,hj⟩ := mem_Ioc.mp hj
  refine ⟨i,j,hij,hj,hci,hvj,?_⟩
  intro l hl
  obtain ⟨hli,hlj⟩ := mem_Ico.mp hl
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩
  · by_contra! hn
    have : l+1 ≤ i := hmax _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hn.le⟩)
    omega
  by_contra! hn
  have : j ≤ l+1 := hmin _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hn.le⟩)
  omega

theorem Cuts.cap (h : Cuts m p q R) (hp : Grid (m+1) p) (hq : Grid m q) : Cap m p q R := by
  intro c v hc hcv hv
  obtain ⟨i,j,hij,hj,hci,hvj,hs⟩ := bracket hp hc hv
  have ha := sum_le_sum_of_subset_of_nonneg (f := fun t => q (t+1) - q t) hs
    (fun l hl _ => (mass hq).1 l (mem_range.mp (mem_filter.mp hl).1))
  rw [sum_Ico_sub q (by omega)] at ha
  have ht : 1 - probability m p q c v ≤ miss q i j := by
    unfold miss probability
    linarith
  refine (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hcv)).trans ?_
  exact (mul_le_mul_of_nonneg_right (sub_le_sub hvj hci) (hq.bounds hij hj).1).trans
    (h i j hij hj)

theorem cap_iff (hp : Grid (m+1) p) (hq : Grid m q) :
    Cap m p q R ↔ Cuts m p q R := ⟨fun h => h.cuts hp hq,fun h => h.cap hp hq⟩

theorem Cuts.strict (h : Cuts m p q R) (hp : Grid (m+1) p) (hq : Grid m q) :
    1/4 < R := by
  have he : ∃ i, i ≤ m ∧ 1/2 ≤ q i := ⟨m,le_rfl,by rw [hq.one]; norm_num⟩
  let i := Nat.find he
  obtain ⟨hi,hu⟩ := Nat.find_spec he
  have hi' : 0 < i := by
    by_contra! h0
    have hlt : q i = 0 := by rw [show i = 0 by omega,hq.zero]
    change 1/2 ≤ q i at hu
    linarith
  have hl : q (i-1) < 1/2 := lt_of_not_ge fun hn =>
    Nat.find_min he (show i-1 < i by omega) ⟨by omega,hn⟩
  have hx := h 0 i hi' (by omega)
  have hy := h i (m+1) (by omega) le_rfl
  simp only [miss,hp.zero,hq.zero,sub_zero,add_zero] at hx
  simp only [miss,hp.one,Nat.add_sub_cancel,hq.one,sub_self,zero_add] at hy
  change 1/2 ≤ q i at hu
  by_contra! hr
  have hs : 1/2 ≤ p i := by
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hp.le_one (show i ≤ m+1 by omega)))]
  nlinarith


end
end Trade
