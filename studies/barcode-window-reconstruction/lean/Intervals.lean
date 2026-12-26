import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
An entry B i d counts bars with support [i,i+d] in the discrete chain.
The rank table uses the same coordinates, counting bars that cover [i,i+d].
All entries outside the finite triangle vanish.
-/
namespace BarWindow
open Finset

abbrev Table := ℕ → ℕ → ℤ

def Cut (n : ℕ) (R : Table) : Prop := ∀ i d, n ≤ i+d → R i d = 0

def Barcode (n : ℕ) (B : Table) : Prop := Cut n B ∧ ∀ i d, 0 ≤ B i d

def row (n : ℕ) (B : Table) (i d : ℕ) : ℤ :=
  ∑ e ∈ range n, if d ≤ e then B i e else 0

def ranks (n : ℕ) (B : Table) : Table
  | 0,d => row n B 0 d
  | i+1,d => ranks n B i (d+1) + row n B (i+1) d

def starts (R : Table) : Table
  | 0,d => R 0 d
  | i+1,d => R (i+1) d - R i (d+1)

def decode (R : Table) (i d : ℕ) : ℤ := starts R i d - starts R i (d+1)

/-- One-step inequalities, including the sign of the square difference. -/
def Shape (R : Table) : Prop :=
  (∀ i d, 0 ≤ R i d) ∧
  (∀ i d, R i (d+1) ≤ R i d) ∧
  (∀ i d, R i (d+1) ≤ R (i+1) d) ∧
  ∀ i d, R i (d+1) + R (i+1) (d+1) ≤ R (i+1) d + R i (d+2)

variable {n : ℕ} {R B : Table}

theorem rank_sum (n : ℕ) (B : Table) (i d : ℕ) :
    ranks n B i d = ∑ b ∈ range (i+1), ∑ e ∈ range n,
      if i+d ≤ b+e then B b e else 0 := by
  induction i generalizing d with
  | zero => simp [ranks, row]
  | succ i ih =>
    rw [ranks, ih, sum_range_succ _ (i+1)]
    have he : i + (d+1) = i+1+d := by omega
    simp only [he, Nat.add_le_add_iff_left, row]

theorem row_step (hb : Cut n B) (i d : ℕ) :
    row n B i d - row n B i (d+1) = B i d := by
  unfold row
  rw [← sum_sub_distrib]
  by_cases h : d < n
  · rw [sum_eq_single_of_mem d (mem_range.mpr h)]
    · simp
    · intro e _ hne
      have he : d+1 ≤ e ↔ d ≤ e := by omega
      simp [he]
  · rw [hb i d (by omega)]
    exact sum_eq_zero fun e he => by
      have := mem_range.mp he
      simp [show ¬d ≤ e by omega,show ¬d+1 ≤ e by omega]

theorem starts_ranks (n : ℕ) (B : Table) (i d : ℕ) :
    starts (ranks n B) i d = row n B i d := by
  cases i <;> simp [starts,ranks]

theorem recover (hb : Cut n B) : decode (ranks n B) = B := by
  funext i d
  rw [decode, starts_ranks, starts_ranks, row_step hb]

theorem ranks_cut (hb : Cut n B) : Cut n (ranks n B) := by
  intro i d hd
  rw [rank_sum]
  apply sum_eq_zero
  intro b h
  have := mem_range.mp h
  apply sum_eq_zero
  intro e _
  split
  · exact hb _ _ (by omega)
  · rfl

theorem starts_cut (hr : Cut n R) : Cut n (starts R) := by
  intro i d hd
  cases i with
  | zero => exact hr _ _ hd
  | succ i => rw [starts,hr _ _ hd, hr i _ (by omega),sub_self]

theorem decode_cut (hr : Cut n R) : Cut n (decode R) := by
  intro i d hd
  rw [decode, starts_cut hr i d hd, starts_cut hr _ _ (by omega), sub_self]

theorem row_decode (hr : Cut n R) (i d : ℕ) :
    row n (decode R) i d = starts R i d := by
  by_cases h : d ≤ n
  · induction h using Nat.decreasingInduction with
    | self =>
      rw [starts_cut hr _ _ (by omega)]
      exact sum_eq_zero fun e he => by simp [show ¬n ≤ e by have := mem_range.mp he; omega]
    | of_succ d _ ih =>
      have := row_step (decode_cut hr) i d
      rw [decode,ih] at this
      omega
  · rw [starts_cut hr _ _ (by omega)]
    exact sum_eq_zero fun e he => by simp [show ¬d ≤ e by have := mem_range.mp he; omega]

theorem reconstruct (hr : Cut n R) : ranks n (decode R) = R := by
  funext i d
  induction i generalizing d with
  | zero => rw [ranks, row_decode hr, starts]
  | succ i ih => rw [ranks, ih, row_decode hr, starts]; omega

theorem shape_ranks (hb : Barcode n B) : Shape (ranks n B) := by
  have hr (i d : ℕ) : 0 ≤ row n B i d := by
    apply sum_nonneg
    intro e _
    split
    · exact hb.2 _ _
    · exact le_rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i d
    rw [rank_sum]
    refine sum_nonneg fun b _ => sum_nonneg fun e _ => ?_
    split
    · exact hb.2 _ _
    · exact le_rfl
  · intro i d
    induction i generalizing d with
    | zero =>
      rw [ranks,ranks]
      exact sub_nonneg.mp ((row_step hb.1 _ _).ge.trans' (hb.2 _ _))
    | succ i ih =>
      rw [ranks,ranks]
      have := row_step hb.1 (i+1) d
      have := hb.2 (i+1) d
      have := ih (d+1)
      omega
  · intro i d
    rw [ranks.eq_2]
    exact le_add_of_nonneg_right (hr _ _)
  · intro i d
    simp only [ranks.eq_2, show d+1+1=d+2 by omega]
    have := row_step hb.1 (i+1) d
    have := hb.2 (i+1) d
    omega

theorem decode_valid (hc : Cut n R) (hs : Shape R) : Barcode n (decode R) := by
  refine ⟨decode_cut hc, ?_⟩
  intro i d
  cases i with
  | zero => exact sub_nonneg.mpr (hs.2.1 0 d)
  | succ i =>
    rw [decode,starts,starts, show d+1+1=d+2 by omega]
    have := hs.2.2.2 i d
    omega

theorem rank_iff : (∃ B, Barcode n B ∧ ranks n B = R) ↔ Cut n R ∧ Shape R := by
  constructor
  · rintro ⟨B,hb,rfl⟩
    exact ⟨ranks_cut hb.1,shape_ranks hb⟩
  · rintro ⟨hc,hs⟩
    exact ⟨_,decode_valid hc hs,reconstruct hc⟩

end BarWindow
