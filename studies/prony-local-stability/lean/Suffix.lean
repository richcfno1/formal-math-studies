import MomentDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sum

/-!
A signed mixture with alternating moment signs has alternating tail masses.
The recursion interpolates a step function by deleting a point on either
side of the cut. It requires no lower bound on gaps between the nodes.
-/

noncomputable section
namespace Prony
namespace Suffix

open Finset
variable {ι : Type*}

def test (z w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ i ∈ s, w i * (-z i)^k

/-- Reweighting by a positive root minus the variable. -/
def tilt (z w : ι → ℝ) (c : ℝ) (i : ι) : ℝ := (c - z i) * w i

/-- The first as many moments as there are labels have the prescribed signs,
with strict inequality at some degree. -/
def Signed (z w : ι → ℝ) (A B : Finset ι) : Prop :=
  (∀ k, k < A.card + B.card → 0 ≤ test z w A k + test z w B k) ∧
    ∃ k, k < A.card + B.card ∧ 0 < test z w A k + test z w B k

lemma test_tilt (z w : ι → ℝ) (s : Finset ι) (c : ℝ) (k : ℕ) :
    test z (tilt z w c) s k = c * test z w s k + test z w s (k+1) := by
  unfold test tilt
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

lemma delete_zero [DecidableEq ι] (z w : ι → ℝ) {s : Finset ι} {i : ι}
    (hi : i ∉ s) (k : ℕ) :
    test z (tilt z w (z i)) (insert i s) k = test z (tilt z w (z i)) s k := by
  simp [test, tilt, sum_insert hi]

/-- Removing a point keeps a strict inequality somewhere in the shorter list.
An endpoint degree can contribute to just one of the new moments. -/
lemma delete_signed {z w : ι → ℝ} {A B C D : Finset ι} {c : ℝ}
    (hs : Signed z w A B) (hc : 0 < c) (hn : 0 < C.card + D.card)
    (hne : C.card + D.card + 1 = A.card + B.card)
    (he : ∀ k, test z (tilt z w c) A k + test z (tilt z w c) B k =
      test z (tilt z w c) C k + test z (tilt z w c) D k) :
    Signed z (tilt z w c) C D := by
  have hform (k : ℕ) :
      test z (tilt z w c) C k + test z (tilt z w c) D k =
        c * (test z w A k + test z w B k) +
          (test z w A (k+1) + test z w B (k+1)) := by
    rw [← he, test_tilt, test_tilt]
    ring
  obtain ⟨hw, k, hk, ht⟩ := hs
  constructor
  · intro j hj
    rw [hform]
    exact add_nonneg (mul_nonneg hc.le (hw j (by omega))) (hw (j+1) (by omega))
  · by_cases h : k < C.card + D.card
    · refine ⟨k, h, ?_⟩
      rw [hform]
      exact add_pos_of_pos_of_nonneg (mul_pos hc ht) (hw (k+1) (by omega))
    · refine ⟨k - 1, by omega, ?_⟩
      rw [hform, show k - 1 + 1 = k by omega]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hw (k-1) (by omega))) ht

lemma neville [DecidableEq ι] (z w : ι → ℝ) (m : ℕ) {B : Finset ι} {i j : ι}
    (hj : j ∉ B) :
    (z j - z i) * ((-1 : ℝ)^(m+1) * ∑ l ∈ insert j B, w l) =
      (-1 : ℝ)^m * (∑ l ∈ insert j B, tilt z w (z i) l) +
      (-1 : ℝ)^(m+1) * ∑ l ∈ B, tilt z w (z j) l := by
  have he : (∑ l ∈ B, tilt z w (z j) l) = ∑ l ∈ insert j B, tilt z w (z j) l := by
    simp [sum_insert hj, tilt]
  rw [he, pow_succ]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold tilt
  ring

/-- The sign of every proper nonempty upper cut. With no lower labels,
only a weak sign holds unless there is just one upper label. -/
theorem cut {z : ι → ℝ} (hz : ∀ i, 0 < z i) (w : ι → ℝ) (A B : Finset ι)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, z i < z j) (hs : Signed z w A B) :
    0 ≤ (-1 : ℝ)^A.card * (∑ i ∈ B, w i) ∧
      (0 < B.card → 0 < A.card ∨ B.card = 1 →
        0 < (-1 : ℝ)^A.card * (∑ i ∈ B, w i)) := by
  classical
  induction A using Finset.induction_on generalizing B w with
  | empty =>
    obtain ⟨hw, k, hk, ht⟩ := hs
    simp only [card_empty, zero_add] at hw hk
    constructor
    · simpa [test] using hw 0 (by omega)
    · intro _ he
      obtain rfl : k = 0 := by simp only [card_empty] at he; omega
      simpa [test] using ht
  | @insert i A hi ihA =>
    induction B using Finset.induction_on generalizing w with
    | empty => simp
    | @insert j B hj ihB =>
      have stepA : Signed z (tilt z w (z i)) A (insert j B) := by
        refine delete_signed hs (hz i) ?_ ?_ fun k => ?_
        · rw [card_insert_of_notMem hj]
          omega
        · rw [card_insert_of_notMem hi]
          omega
        · rw [delete_zero _ _ hi]
      have stepB : Signed z (tilt z w (z j)) (insert i A) B := by
        refine delete_signed hs (hz j) ?_ ?_ fun k => ?_
        · rw [card_insert_of_notMem hi]
          omega
        · rw [card_insert_of_notMem hj, add_assoc]
        · rw [delete_zero _ _ hj]
      obtain ⟨ha, hsa⟩ := ihA _ _ (fun l hl => hsep l (mem_insert_of_mem hl)) stepA
      obtain ⟨hb, hsb⟩ := ihB _ (fun l hl k hk => hsep l hl k (mem_insert_of_mem hk)) stepB
      have hz' := sub_pos.mpr (hsep i (mem_insert_self ..) j (mem_insert_self ..))
      rw [card_insert_of_notMem hi] at hb hsb ⊢
      have hstrict : 0 < (-1 : ℝ)^(A.card+1) * (∑ l ∈ insert j B, w l) := by
        rw [← mul_pos_iff_of_pos_left hz', neville z w _ hj]
        by_cases h : 0 < B.card
        · exact add_pos_of_nonneg_of_pos ha (hsb h (.inl (by omega)))
        · rw [card_insert_of_notMem hj] at hsa
          exact add_pos_of_pos_of_nonneg (hsa (by omega) (.inr (by omega))) hb
      exact ⟨hstrict.le, fun _ _ => hstrict⟩

variable {n : ℕ} {L U : ℝ} {m p : ℕ → ℝ} {x a y b : Fin n → ℝ}

/-- Convert a cut of a pair of rules to the signed formulation. -/
lemma signed_pair (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (hd : ∃ k, k < 2*n ∧ m k ≠ p k)
    (A B C D : Finset (Fin n))
    (hxsplit : ∀ f : Fin n → ℝ, (∑ i ∈ A, f i) + (∑ i ∈ C, f i) = ∑ i, f i)
    (hysplit : ∀ f : Fin n → ℝ, (∑ i ∈ B, f i) + (∑ i ∈ D, f i) = ∑ i, f i)
    (hcard : A.card + B.card + (C.card + D.card) = 2*n) :
    Signed (Sum.elim x y) (Sum.elim a (-b)) (A.disjSum B) (C.disjSum D) := by
  have eq (k : ℕ) (hk : k < 2*n) :
      test (Sum.elim x y) (Sum.elim a (-b)) (A.disjSum B) k +
      test (Sum.elim x y) (Sum.elim a (-b)) (C.disjSum D) k =
        (-1 : ℝ)^k * m k - (-1 : ℝ)^k * p k := by
    simp only [test, sum_disjSum, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    rw [add_add_add_comm, hxsplit, hysplit, hx.exactness k hk, hy.exactness k hk,
      mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [neg_pow]
      ring
    · refine sum_congr rfl fun i _ => ?_
      rw [neg_pow]
      ring
  unfold Signed
  rw [card_disjSum, card_disjSum, hcard]
  constructor
  · intro k hk
    rw [eq k hk]
    exact sub_nonneg.mpr (h k hk)
  · obtain ⟨k, hk, hne⟩ := hd
    refine ⟨k, hk, ?_⟩
    rw [eq k hk]
    apply sub_pos.mpr
    refine (h k hk).lt_of_ne fun he => hne ?_
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he.symm

lemma split_open (i : Fin n) (f : Fin n → ℝ) :
    (∑ j ∈ Iio i, f j) + (∑ j ∈ Ici i, f j) = ∑ j, f j := by
  have hd : Disjoint (Iio i) (Ici i) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_Iio.mp hj).not_ge (mem_Ici.mp hj')
  rw [← sum_union hd, show Iio i ∪ Ici i = univ by
    ext j
    simp [lt_or_ge j i]]

lemma split_closed (i : Fin n) (f : Fin n → ℝ) :
    (∑ j ∈ Iic i, f j) + (∑ j ∈ Ioi i, f j) = ∑ j, f j := by
  have hd : Disjoint (Iic i) (Ioi i) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_Ioi.mp hj').not_ge (mem_Iic.mp hj)
  rw [← sum_union hd, show Iic i ∪ Ioi i = univ by
    ext j
    simp [le_or_gt j i]]

/-- The two rules have strictly interleaved upper tail weights.
At the full cut one only has the weak order of the zeroth moments. -/
theorem sandwich (hx : Rule L U m x a) (hy : Rule L U p y b) (hL : 0 ≤ L)
    (h : Alt n m p) (hd : ∃ k, k < 2*n ∧ m k ≠ p k)
    (hxy : ∀ i, x i < y i) (hyx : ∀ i j, i < j → y i < x j) (i : Fin n) :
    (∑ j ∈ Ioi i, a j) < (∑ j ∈ Ici i, b j) ∧
      (0 < i.val → (∑ j ∈ Ici i, b j) < ∑ j ∈ Ici i, a j) := by
  have hz (u : Fin n ⊕ Fin n) : 0 < Sum.elim x y u := by
    cases u with
    | inl l => exact hL.trans_lt (hx.left l)
    | inr l => exact hL.trans_lt (hy.left l)
  constructor
  · have hs := signed_pair hx hy h hd _ _ _ _ (split_closed i) (split_open i)
      (by rw [Fin.card_Iic, Fin.card_Iio, Fin.card_Ioi, Fin.card_Ici]; omega)
    have sep : ∀ u ∈ (Iic i).disjSum (Iio i), ∀ v ∈ (Ioi i).disjSum (Ici i),
        Sum.elim x y u < Sum.elim x y v := by
      intro u hu v hv
      rcases mem_disjSum.mp hu with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;>
        rcases mem_disjSum.mp hv with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
        simp only [mem_Iic, mem_Iio, mem_Ioi, mem_Ici] at hl hr
      · exact hx.mono (hl.trans_lt hr)
      · exact (hx.mono.monotone (hl.trans hr)).trans_lt (hxy r)
      · exact hyx l r (hl.trans hr)
      · exact hy.mono (hl.trans_le hr)
    have hs' := (cut hz _ _ _ sep hs).2
      (by rw [card_disjSum, Fin.card_Ioi, Fin.card_Ici]; omega)
      (.inl (by rw [card_disjSum, Fin.card_Iic, Fin.card_Iio]; omega))
    rw [card_disjSum, Fin.card_Iic, Fin.card_Iio,
      show i.val + 1 + i.val = 2*i.val + 1 by omega, pow_succ, pow_mul, sum_disjSum] at hs'
    simpa [neg_sq, sum_neg_distrib, sub_eq_add_neg] using hs'
  · intro hi
    have hs := signed_pair hx hy h hd _ _ _ _ (split_open i) (split_open i)
      (by rw [Fin.card_Iio, Fin.card_Ici]; omega)
    have sep : ∀ u ∈ (Iio i).disjSum (Iio i), ∀ v ∈ (Ici i).disjSum (Ici i),
        Sum.elim x y u < Sum.elim x y v := by
      intro u hu v hv
      rcases mem_disjSum.mp hu with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;>
        rcases mem_disjSum.mp hv with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
        simp only [mem_Iio, mem_Ici] at hl hr
      · exact hx.mono (hl.trans_le hr)
      · exact (hx.mono (hl.trans_le hr)).trans (hxy r)
      · exact hyx l r (hl.trans_le hr)
      · exact hy.mono (hl.trans_le hr)
    have hs' := (cut hz _ _ _ sep hs).2
      (by rw [card_disjSum, Fin.card_Ici]; omega)
      (.inl (by rw [card_disjSum, Fin.card_Iio]; omega))
    rw [card_disjSum, Fin.card_Iio, ← two_mul, pow_mul, sum_disjSum] at hs'
    simpa [neg_sq, sum_neg_distrib, sub_eq_add_neg] using hs'

end Suffix
end Prony
