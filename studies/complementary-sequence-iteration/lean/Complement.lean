import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Wu
open Finset

/-- B is the omitted sequence. Zero is a dummy entry. -/
structure Valid (B : ℕ → ℕ) : Prop where
  zero : B 0 = 0
  inc : StrictMono B

def omitted (B : ℕ → ℕ) (y : ℕ) : Prop := ∃ i, B i = y

noncomputable section
open scoped Classical
def countB (B : ℕ → ℕ) (x : ℕ) :=
  ((Icc 1 x).filter (omitted B)).card
def countP (B : ℕ → ℕ) (x : ℕ) :=
  ((Icc 1 x).filter (fun y => ¬ omitted B y)).card

/-- The n-th positive integer not in B. -/
structure Target (B : ℕ → ℕ) (n y : ℕ) : Prop where
  pos : 0 < y
  kept : ¬ omitted B y
  index : countP B y = n

variable {B : ℕ → ℕ} {x y n t : ℕ}

theorem count_sum (B : ℕ → ℕ) (x : ℕ) : countB B x + countP B x = x := by
  rw [countB,countP,card_filter_add_card_filter_not,Nat.card_Icc]
  omega

theorem count_mono (B : ℕ → ℕ) : Monotone (countP B) := by
  intro x y h
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

theorem rank (v : Valid B) (x : ℕ) :
    B (countB B x) ≤ x ∧ x < B (countB B x+1) := by
  let r := Nat.findGreatest (fun i => B i ≤ x) x
  have hr : B r ≤ x := Nat.findGreatest_spec (P := fun i => B i ≤ x) (Nat.zero_le x) (by rw [v.zero];omega)
  have ha (i : ℕ) : i ≤ r ↔ B i ≤ x :=
    ⟨fun h => (v.inc.monotone h).trans hr,
     fun h => Nat.le_findGreatest ((show i ≤ B i from v.inc.id_le i).trans h) h⟩
  have he : (Icc 1 x).filter (omitted B) = (Icc 1 r).image B := by
    ext a
    simp only [mem_filter, mem_Icc, omitted, mem_image]
    constructor
    · rintro ⟨⟨hp,h⟩,i,rfl⟩
      have : B 0 < B i := by rw [v.zero]; omega
      exact ⟨i,⟨v.inc.lt_iff_lt.mp this,(ha i).mpr h⟩,rfl⟩
    · rintro ⟨i,⟨hp,h⟩,rfl⟩
      have h0 := v.inc (show 0 < i from hp)
      rw [v.zero] at h0
      exact ⟨⟨h0,(ha i).mp h⟩,i,rfl⟩
  rw [countB, he,card_image_of_injective _ v.inc.injective,Nat.card_Icc,Nat.add_sub_cancel]
  exact ⟨hr, lt_of_not_ge (fun h => (Nat.not_succ_le_self r) ((ha _).mpr h))⟩

theorem index_le (v : Valid B) : t ≤ countB B x ↔ B t ≤ x :=
  ⟨fun h => (v.inc.monotone h).trans (rank v x).1,fun h => by
    have := v.inc.lt_iff_lt.mp (h.trans_lt (rank v x).2)
    omega⟩

theorem omitted_index (v : Valid B) (t : ℕ) : countB B (B t) = t := by
  apply le_antisymm
  · exact v.inc.le_iff_le.mp (rank v _).1
  · exact (index_le v).mpr le_rfl

theorem Target.balance (h : Target B n y) : y = n + countB B y := by
  have h₁ := count_sum B y
  rw [h.index] at h₁
  omega

theorem Target.left (h : Target B n y) (v : Valid B) : B (countB B y) < y :=
  lt_of_le_of_ne (rank v y).1 fun he => h.kept ⟨_,he⟩

theorem bracket (v : Valid B) (h : B t < y) (h' : y < B (t+1)) :
    countB B y = t ∧ Target B (y-t) y := by
  have ht : countB B y = t := by
    have := (index_le v).mpr h.le
    have hi : ¬ t+1 ≤ countB B y := fun he => h'.not_ge ((index_le v).mp he)
    omega
  refine ⟨ht,⟨?_,?_,?_⟩⟩
  · omega
  · rintro ⟨i,rfl⟩
    have h₁ := v.inc.lt_iff_lt.mp h
    have h₂ := v.inc.lt_iff_lt.mp h'
    omega
  · have := count_sum B y; omega

theorem Target.before (h : Target B n y) (hl : x < y) : countP B x < n := by
  rw [← h.index]
  apply card_lt_card
  refine ⟨filter_subset_filter _ (Icc_subset_Icc_right hl.le),?_⟩
  intro hs
  have hy := hs (mem_filter.mpr ⟨mem_Icc.mpr ⟨h.pos,le_rfl⟩,h.kept⟩)
  exact hl.not_ge (mem_Icc.mp (mem_filter.mp hy).1).2

theorem Target.unique (h : Target B n y) (h' : Target B n x) : x = y := by
  rcases lt_trichotomy x y with he|he|he
  · have := h.before he; rw [h'.index] at this; omega
  · exact he
  · have := h'.before he; rw [h.index] at this; omega

end
end Wu
