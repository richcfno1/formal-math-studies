import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A portfolio outcome is the finite subset of triggered names. A law
is a finite mixture of point masses, represented by its expectation. -/

noncomputable section
namespace Risk
open Finset

abbrev VectorR := ℕ → ℝ
abbrev Expect := (Finset ℕ → ℝ) → ℝ

inductive Law (A : Finset ℕ) : Expect → Prop where
  | point {S : Finset ℕ} (h : S ⊆ A) : Law A (fun f => f S)
  | mix {P Q : Expect} (hP : Law A P) (hQ : Law A Q)
      {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      Law A (fun f => t * P f + (1-t) * Q f)

def margin (P : Expect) (i : ℕ) := P (fun S => if i ∈ S then 1 else 0)
def hinge (k j : ℕ) : ℝ := max ((k:ℝ)-j) 0
def calls (P : Expect) (j : ℕ) := P (fun S => hinge S.card j)
def tail (C : VectorR) (j : ℕ) := C j - C (j+1)
def atom (C : VectorR) : VectorR
  | 0 => 1 - tail C 0
  | j+1 => tail C j - tail C (j+1)

def Realizes (A : Finset ℕ) (p C : VectorR) :=
  ∃ P, Law A P ∧ (∀ i ∈ A, margin P i = p i) ∧ calls P = C

structure Valid (A : Finset ℕ) (p C : VectorR) : Prop where
  mean : C 0 = ∑ i ∈ A, p i
  ends : ∀ j, A.card ≤ j → C j = 0
  nn : ∀ j, 0 ≤ tail C j
  one : ∀ j, tail C j ≤ 1
  convex : ∀ j, tail C (j+1) ≤ tail C j
  cuts : ∀ B ⊆ A, C B.card + ∑ i ∈ B, p i ≤ C 0

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}

theorem Law.congr (h : Law A P) {f g : Finset ℕ → ℝ} (he : ∀ S ⊆ A, f S = g S) :
    P f = P g := by
  induction h with
  | point hs => exact he _ hs
  | mix _ _ _ _ hp hq => dsimp only; rw [hp,hq]

theorem Law.add (h : Law A P) (f g : Finset ℕ → ℝ) :
    P (fun S => f S + g S) = P f + P g := by
  induction h with
  | point _ => rfl
  | mix _ _ _ _ hp hq => dsimp only; rw [hp,hq]; ring

theorem Law.mul (h : Law A P) (c : ℝ) (f : Finset ℕ → ℝ) :
    P (fun S => c * f S) = c * P f := by
  induction h with
  | point _ => rfl
  | mix _ _ _ _ hp hq => dsimp only; rw [hp,hq]; ring

theorem Law.const (h : Law A P) (c : ℝ) : P (fun _ => c) = c := by
  induction h with
  | point _ => rfl
  | mix _ _ _ _ hp hq => dsimp only; rw [hp,hq]; ring

theorem Law.sum (h : Law A P) (B : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :
    P (fun S => ∑ i ∈ B, f i S) = ∑ i ∈ B, P (f i) := by
  induction h with
  | point _ => rfl
  | mix _ _ _ _ hp hq => dsimp only; rw [hp,hq,sum_add_distrib,← mul_sum,← mul_sum]

theorem Law.mono (h : Law A P) {f g : Finset ℕ → ℝ} (he : ∀ S ⊆ A, f S ≤ g S) :
    P f ≤ P g := by
  induction h with
  | point hs => exact he _ hs
  | mix _ _ ht ht' hp hq =>
    exact add_le_add (mul_le_mul_of_nonneg_left hp ht)
      (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht'))

theorem hinge_tail (k j : ℕ) :
    hinge k j - hinge k (j+1) = if j < k then 1 else 0 := by
  unfold hinge
  push_cast
  split
  next h =>
    have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]; ring
  next h =>
    have h' : (k:ℝ) ≤ j := by exact_mod_cast le_of_not_gt h
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]; ring

theorem Law.tail (h : Law A P) (j : ℕ) :
    Risk.tail (calls P) j = P (fun S => if j < S.card then 1 else 0) := by
  induction h with
  | point _ => exact hinge_tail _ _
  | mix _ _ _ _ hp hq =>
    unfold Risk.tail calls at *
    dsimp only
    rw [← hp,← hq]; ring

theorem Law.atom (h : Law A P) (j : ℕ) :
    Risk.atom (calls P) j = P (fun S => if S.card = j then 1 else 0) := by
  cases j with
  | zero =>
    rw [Risk.atom,h.tail,sub_eq_iff_eq_add,← h.add]
    conv => lhs; rw [← h.const 1]
    apply h.congr
    intro S _
    split_ifs <;> norm_num <;> omega
  | succ j =>
    rw [Risk.atom,h.tail,h.tail,sub_eq_iff_eq_add,← h.add]
    apply h.congr
    intro S _
    split_ifs <;> norm_num <;> omega

theorem Law.count (h : Law A P) (B : Finset ℕ) :
    ∑ i ∈ B, margin P i = P (fun S => ((B ∩ S).card : ℝ)) := by
  unfold margin
  rw [← h.sum B (fun i S => if i ∈ S then 1 else 0)]
  simp only [sum_boole,filter_mem_eq_inter]

theorem hinge_zero (k : ℕ) : hinge k 0 = k := by
  simp [hinge]

theorem hinge_end (h : i ≤ j) : hinge i j = 0 :=
  max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))

theorem Law.valid (h : Law A P) (hm : ∀ i ∈ A, margin P i = p i) :
    Valid A p (calls P) := by
  constructor
  · rw [← sum_congr (s₁ := A) rfl hm,h.count A]
    apply h.congr
    intro S hs
    rw [inter_eq_right.mpr hs,hinge_zero]
  · intro j hj
    exact (h.congr (g := fun _ => 0)
      (fun _ hs => hinge_end ((card_le_card hs).trans hj))).trans (h.const 0)
  · intro j
    rw [h.tail]
    exact (h.const 0).symm.le.trans (h.mono (fun _ _ => by split <;> norm_num))
  · intro j
    rw [h.tail]
    exact le_trans (h.mono (g := fun _ => 1) (fun _ _ => by split <;> norm_num))
      (h.const 1).le
  · intro j
    rw [h.tail,h.tail]
    apply h.mono
    intro S _
    split_ifs <;> norm_num
    omega
  · intro B hB
    rw [← sum_congr (s₁ := B) rfl (fun i hi => hm i (hB hi)),h.count B]
    unfold calls
    rw [← h.add]
    apply h.mono
    intro S _
    have hu : ((B ∩ S).card:ℝ) ≤ B.card := by
      exact_mod_cast card_le_card (inter_subset_left (s₁ := B) (s₂ := S))
    have hv : ((B ∩ S).card:ℝ) ≤ S.card := by
      exact_mod_cast card_le_card (inter_subset_right (s₁ := B) (s₂ := S))
    rw [hinge_zero,hinge,← max_add_add_right,max_le_iff]
    constructor <;> linarith

end Risk
