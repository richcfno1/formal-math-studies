import Pointed
import Rigidity
import Transpose

/-!
Uniform graph thickening: the tree minimum, the number of classes attaining
it, equality on general connected bases and finite marked-vertex recovery.
-/

namespace Bundle
open Finset
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {m r : ℤ}

/-- Number of minimum classes, including the entire nonspecial tail. -/
def minimumCount (n : ℕ) (m r : ℤ) : ℕ :=
  if r < (n - 1 : ℤ) * (m - 1) then specialCount n m r else m.toNat ^ (n - 1)

/-- The tree case, simultaneously for all positive edge multiplicities
and all nonnegative target ranks. Prices distinguish classes at fixed degree. -/
theorem minimum_and_count (hG : G.IsTree) (hm : 1 ≤ m) (hr : 0 ≤ r) :
    Gonality G m r (bound (Fintype.card V) m r) ∧
    Nat.card (Winners G m r) = minimumCount (Fintype.card V) m r := by
  classical
  have : Nonempty V := hG.connected.nonempty
  have hn : (1 : ℤ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨tree_gonality hm hr hG, ?_⟩
  simp only [minimumCount, ← gain_pos_iff hn hm hr]
  split
  next hg => exact count_special hm hr hG hg
  next hg => exact count_tail hm hG (le_antisymm (le_of_not_gt hg) (gain_nonneg ..))

/-- Transposing the vertex count and the edge multiplicity gives equal
gonality sequences, for arbitrary choices of the two underlying trees. -/
theorem transpose_sequence (hG : G.IsTree) (hH : H.IsTree) (hr : 0 ≤ r) :
    ∃ d, Gonality G (Fintype.card W) r d ∧ Gonality H (Fintype.card V) r d := by
  have : Nonempty V := hG.connected.nonempty
  have : Nonempty W := hH.connected.nonempty
  refine ⟨_, (minimum_and_count hG (m := Fintype.card W)
    (by exact_mod_cast Fintype.card_pos) hr).1, ?_⟩
  rw [bound_symm]
  exact (minimum_and_count hH (by exact_mod_cast Fintype.card_pos) hr).1

/-- Despite agreement at every rank, the minimum loci at rank two
have different cardinalities as soon as the sizes are n and n+1, n ≥ 3. -/
theorem rank_two_separation (hG : G.IsTree) (hH : H.IsTree)
    (hn : 3 ≤ Fintype.card V) (hw : Fintype.card W = Fintype.card V + 1) :
    Nat.card (Winners G (Fintype.card W) 2) = Fintype.card V + 1 ∧
    Nat.card (Winners H (Fintype.card V) 2) = Fintype.card V + 2 := by
  have a := (minimum_and_count hG (m := Fintype.card W) (r := 2) (by omega) (by omega)).2
  have b := (minimum_and_count hH (m := Fintype.card V) (r := 2) (by omega) (by omega)).2
  have hg : 2 < (Fintype.card V - 1 : ℤ) * (Fintype.card W - 1 : ℤ) := by
    have h : (3 : ℤ) ≤ Fintype.card V := by omega
    have h' : (4 : ℤ) ≤ Fintype.card W := by omega
    nlinarith
  rw [a,b,minimumCount,minimumCount,ite_eq_left hg,ite_eq_left (by rw [mul_comm]; exact hg),
    hw, Nat.cast_add, Nat.cast_one]
  exact rank_two_counts hn

/-- A tied optimum, with four defect placements for each orientation. -/
theorem square_example : bound 4 4 4 = 11 ∧ minimumCount 4 4 4 = 8 := by decide

/-- A nonspecial example where the admissible rectangle set is empty. -/
theorem large_example : bound 3 2 8 = 10 ∧ minimumCount 3 2 8 = 4 := by decide

/-- The transition has a one-unit parity correction. -/
theorem transition_example :
    transition 4 2 = 5 ∧ bound 4 4 2 = 7 ∧ bound 4 5 2 = 8 := by decide

end Bundle
