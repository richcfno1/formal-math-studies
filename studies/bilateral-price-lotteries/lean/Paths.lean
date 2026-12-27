import Trade
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Price design is a system of forward difference constraints.
The shortest path from the left sentinel, truncated at one, gives
the coordinatewise greatest feasible menu whenever a menu exists. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}

def step (q : ℕ → ℝ) (R : ℝ) (i j : ℕ) : ℝ :=
  if 0 < miss q i j then min 1 (R / miss q i j) else 1

theorem le_step {x : ℝ} (hr : 0 ≤ R) (hm : 0 ≤ miss q i j) (hx : x ≤ 1) :
    x ≤ step q R i j ↔ x * miss q i j ≤ R := by
  rcases hm.eq_or_lt with h | h
  · simp [step,← h,hx,hr]
  rw [step, ite_eq_left h,le_min_iff, and_iff_right hx,le_div_iff₀ h]

theorem step_le (q : ℕ → ℝ) (R : ℝ) (i j : ℕ) : step q R i j ≤ 1 := by
  unfold step
  split
  · exact min_le_left _ _
  exact le_rfl

theorem step_lb (h : Grid m q) (hr : 1/4 ≤ R) (hij : i < j) (hj : j ≤ m+1) :
    1/4 ≤ step q R i j := by
  rw [le_step (by linarith) (h.bounds hij hj).1 (by norm_num)]
  linarith [(h.bounds hij hj).2]

theorem step_mul (h : Grid m q) (hr : 0 ≤ R) (hij : i < j) (hj : j ≤ m+1) :
    step q R i j * miss q i j ≤ R :=
  (le_step hr (h.bounds hij hj).1 (step_le _ _ _ _)).mp le_rfl

theorem step_mono (h : Grid m q) (hr : 1/4 ≤ R) (hij : i < j)
    (hjk : j ≤ k) (hk : k ≤ m+1) : step q R i j ≤ step q R i k := by
  rw [le_step (by linarith) (h.bounds (by omega : i < k) hk).1 (step_le _ _ _ _)]
  have hh : miss q i k ≤ miss q i j := by
    unfold miss
    linarith [h.mono (show j-1 ≤ k-1 by omega) (by omega)]
  exact (mul_le_mul_of_nonneg_left hh ((by norm_num : (0:ℝ) ≤ 1/4).trans
    (step_lb h hr hij (by omega)))).trans (step_mul h (by linarith) hij (by omega))

inductive Walk (q : ℕ → ℝ) (R : ℝ) : ℕ → ℝ → Prop
  | nil : Walk q R 0 0
  | snoc {i j x} (w : Walk q R i x) (h : i < j) : Walk q R j (x + step q R i j)

variable {x : ℝ}

theorem routes (q : ℕ → ℝ) (R : ℝ) (i : ℕ) : {x | Walk q R i x}.Nonempty := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact ⟨0,.nil⟩
  exact ⟨_,Walk.snoc .nil h⟩

theorem Walk.nonneg (w : Walk q R i x) (h : Grid m q) (hr : 1/4 ≤ R) (hi : i ≤ m+1) :
    0 ≤ x := by
  induction w with
  | nil => exact le_rfl
  | @snoc i j x w hij ih =>
    linarith only [ih (by omega), step_lb h hr hij hi]

theorem Cuts.walk (c : Cuts m p q R) (hp : Grid (m+1) p) (hq : Grid m q)
    (w : Walk q R i x) (hi : i ≤ m+1) : p i ≤ x := by
  have h0 := (c.cap hp hq).nonneg
  induction w with
  | nil => exact hp.zero.le
  | @snoc i j x w hij ih =>
    have he : p j - p i ≤ step q R i j :=
      (le_step h0 (hq.bounds hij hi).1
        ((sub_le_self _ (hp.nonneg (by omega))).trans (hp.le_one hi))).mpr (c i j hij hi)
    linarith only [ih (by omega),he]

def reach (q : ℕ → ℝ) (R : ℝ) (i : ℕ) := sInf {x | Walk q R i x}

def greatest (q : ℕ → ℝ) (R : ℝ) (i : ℕ) := min 1 (reach q R i)

theorem reach_le (h : Grid m q) (hr : 1/4 ≤ R) (hi : i ≤ m+1) (w : Walk q R i x) :
    reach q R i ≤ x :=
  csInf_le (s := {y | Walk q R i y}) ⟨0, fun _ hw => Walk.nonneg hw h hr hi⟩ w

theorem reach_mono (h : Grid m q) (hr : 1/4 ≤ R) (hij : i ≤ j) (hj : j ≤ m+1) :
    reach q R i ≤ reach q R j := by
  apply le_csInf (routes q R j)
  intro x w
  change Walk q R j x at w
  induction w with
  | nil =>
    have he : i = 0 := by omega
    rw [he]
    exact reach_le h hr (by omega) .nil
  | @snoc a b y w hab ih =>
    rcases le_or_gt i a with hia | hia
    · linarith only [ih hia (by omega), step_lb h hr hab hj]
    exact (reach_le h hr (by omega) (w.snoc hia)).trans
      (add_le_add_right (step_mono h hr hia hij hj) _)

theorem reach_add (h : Grid m q) (hr : 1/4 ≤ R) (hij : i < j) (hj : j ≤ m+1) :
    reach q R j - reach q R i ≤ step q R i j := by
  rw [sub_le_comm]
  apply le_csInf (routes q R i)
  intro x w
  exact sub_le_iff_le_add.mpr (reach_le h hr hj (Walk.snoc w hij))

theorem Cuts.greatest (c : Cuts m p q R) (hp : Grid (m+1) p) (hq : Grid m q)
    (hi : i ≤ m+1) : p i ≤ Trade.greatest q R i :=
  le_min (hp.le_one hi) (le_csInf (routes q R i) (fun _ w => c.walk hp hq w hi))

theorem build (h : Grid m q) (hr : 1/4 ≤ R)
    (hw : ∀ x, Walk q R (m+1) x → 1 ≤ x) :
    Grid (m+1) (greatest q R) ∧ Cap m (greatest q R) q R := by
  have hg : Grid (m+1) (greatest q R) := by
    constructor
    · have he : 0 ≤ reach q R 0 := le_csInf (routes q R 0)
        (fun _ w => Walk.nonneg w h hr (by omega))
      rw [greatest, le_antisymm (reach_le h hr (by omega) Walk.nil) he, min_eq_right zero_le_one]
    · exact min_eq_left (le_csInf (routes q R _) hw)
    intro i j hij hj
    exact min_le_min le_rfl (reach_mono h hr hij hj)
  refine ⟨hg, (cap_iff hg h).mpr ?_⟩
  intro i j hij hj
  rw [← le_step (by linarith) (h.bounds hij hj).1
    ((sub_le_self _ (hg.nonneg (by omega))).trans (hg.le_one hj))]
  unfold greatest
  rcases le_total (reach q R i) 1 with he | he
  · rw [min_eq_right he]
    exact (sub_le_sub_right (min_le_right _ _) _).trans (reach_add h hr hij hj)
  rw [min_eq_left he]
  linarith only [min_le_left (1 : ℝ) (reach q R j), step_lb h hr hij hj]

def Design (m : ℕ) (q : ℕ → ℝ) (R : ℝ) : Prop := ∃ p, Grid (m+1) p ∧ Cap m p q R

theorem path_test (hq : Grid m q) :
    Design m q R ↔ 1/4 ≤ R ∧ ∀ x, Walk q R (m+1) x → 1 ≤ x := by
  constructor
  · rintro ⟨p,hp,h⟩
    have c := h.cuts hp hq
    exact ⟨(c.strict hp hq).le, fun _ w => hp.one.symm.trans_le (c.walk hp hq w le_rfl)⟩
  rintro ⟨hr,hw⟩
  exact ⟨_,build hq hr hw⟩

end
end Trade
