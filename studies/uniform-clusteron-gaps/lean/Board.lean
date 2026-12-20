import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

open Finset
namespace Clusteron
noncomputable section

/-- Only the first n entries are used. Room i is 2*i minus its height. -/
abbrev State := ℕ → ℤ
def flat : State := fun i => i
def room (h : State) (i : ℕ) : ℤ := 2*i - h i
def key (h : State) (i : ℕ) : ℤ := h i - i

def choices (n : ℕ) (h : State) : Finset ℕ :=
  (range n).filter fun i => i+1 < n ∧ room h (i+1) = room h i + 1

/-- In an occupied run, translate the chosen prefix left by one and
the complementary suffix right by one. -/
def move (h : State) (k : ℕ) : State := fun i =>
  if key h i = key h k then if i ≤ k then h i + 1 else h i - 1 else h i

structure Valid (n : ℕ) (h : State) : Prop where
  bounds : ∀ i, i < n → 0 ≤ h i ∧ h i < n
  ordered : ∀ i j, i ≤ j → j < n → key h j ≤ key h i
  drop : ∀ i j, i ≤ j → j < n → h i ≤ h j + 1
  varies : ∃ i, i < n ∧ h i ≠ h 0

theorem valid_flat {n : ℕ} (hn : 2 ≤ n) : Valid n flat := by
  refine ⟨?_,?_,?_,⟨1,by omega,by decide⟩⟩
  all_goals simp only [flat,key];intros;omega

theorem choice_iff {n k : ℕ} {h : State} :
    k ∈ choices n h ↔ k+1 < n ∧ key h (k+1) = key h k := by
  rw [choices,mem_filter,mem_range]
  unfold room key
  omega

theorem room_order {n i j : ℕ} {h : State} (v : Valid n h) (hij : i < j) (hj : j < n) :
    room h i < room h j := by
  have H := v.ordered i j hij.le hj
  unfold key at H
  unfold room
  omega

def block (n : ℕ) (h : State) (g : ℤ) :=
  (range n).filter fun i => key h i = g

theorem block_bounds {n : ℕ} {h : State} {g : ℤ}
    (v : Valid n h) (hb : (block n h g).Nonempty) :
    ∃ a b : ℕ, a ≤ b ∧ b < n ∧ ∀ i, i < n →
      (key h i = g ↔ a ≤ i ∧ i ≤ b) := by
  let s := block n h g
  let a := s.min' hb
  let b := s.max' hb
  have ha : a ∈ s := s.min'_mem hb
  have he : b ∈ s := s.max'_mem hb
  have hl : a ≤ b := min'_le _ _ he
  obtain ⟨_,ka⟩ := mem_filter.mp ha
  obtain ⟨hn,kb⟩ := mem_filter.mp he
  rw [mem_range] at hn
  refine ⟨a,b,hl,hn,fun i hi => ⟨?_,?_⟩⟩
  · intro H
    have hm : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi,H⟩
    exact ⟨min'_le _ _ hm,le_max' _ _ hm⟩
  · rintro ⟨u,w⟩
    have := v.ordered a i u hi
    have := v.ordered i b w hn
    omega

theorem cut_block {n a b : ℕ} {h : State} {g : ℤ} (hb : b < n)
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b)) :
    {i ∈ choices n h | key h i = g} = Ico a b := by
  ext i
  simp only [mem_filter,choice_iff,mem_Ico]
  constructor
  · rintro ⟨⟨hi,hk⟩,hg⟩
    exact ⟨((H i (by omega)).mp hg).1,((H (i+1) hi).mp (hk.trans hg)).2⟩
  · rintro ⟨h1,h2⟩
    have hx := (H i (by omega)).mpr ⟨h1,h2.le⟩
    exact ⟨⟨by omega,((H (i+1) (by omega)).mpr ⟨by omega,h2⟩).trans hx.symm⟩,hx⟩

end
end Clusteron
