import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# Ferrers boards and the hit transform

Column i occupies the last b i rows, so the smallest row is vacant
whenever the tallest column is shorter than the enclosing square.
-/

namespace Rook
open Finset Equiv
noncomputable section
variable {n : ℕ}

abbrev Board (n : ℕ) := Fin n → ℕ
abbrev Assignment (n : ℕ) := Perm (Fin n)

def Ferrers (b : Board n) := Monotone b ∧ ∀ i, b i ≤ n
def area (b : Board n) := ∑ i, b i
def root (b : Board n) (i : Fin n) : ℤ := b i - (i.val : ℤ)
def roots (b : Board n) : Multiset ℤ := univ.val.map (root b)

def cell (b : Board n) (σ : Assignment n) (i : Fin n) : ℕ :=
  if n ≤ b i + (σ i).val then 1 else 0

def hits (b : Board n) (σ : Assignment n) := ∑ i, cell b σ i

def score (b : Board n) (f : ℕ → ℝ) := ∑ σ, f (hits b σ)

def test (n t h : ℕ) : ℝ := (t+h).choose n

def eval (M : Multiset ℤ) (t : ℕ) : ℝ :=
  (M.map fun r : ℤ => (t : ℝ) + r).prod

theorem hit_bound (b : Board n) (σ : Assignment n) : hits b σ ≤ n := by
  simpa [hits] using sum_le_sum (s := univ) (f := cell b σ) (g := fun _ => 1)
    (fun _ _ => by unfold cell; split <;> decide)

theorem roots_card (b : Board n) : (roots b).card = n := by simp [roots]

theorem roots_sum (b : Board n) : (roots b).sum = (area b : ℤ) - ∑ i : Fin n, (i.val : ℤ) := by
  change (∑ i, root b i) = _
  simp [area, root, sum_sub_distrib]

theorem eval_roots (b : Board n) (t : ℕ) :
    eval (roots b) t = ∏ i, ((t : ℝ) + b i - i.val) := by
  rw [eval, roots, Multiset.map_map]
  change (∏ i, ((t : ℝ) + root b i)) = _
  simp [root, ← add_sub_assoc]

def dropFirst (b : Board (n+1)) : Board n := fun i => b i.succ

theorem insert_cell (b : Board (n+1)) (hs : ∀ i, b i ≤ n) (σ : Assignment n)
    (p : Fin (n+1)) (i : Fin n) :
    cell b (Perm.decomposeFin.symm (p,σ)) i.succ +
      (if p = (σ i).succ then cell (dropFirst b) σ i else 0) = cell (dropFirst b) σ i := by
  unfold cell
  rw [Perm.decomposeFin_symm_apply_succ]
  by_cases he : p = (σ i).succ
  · rw [he, swap_apply_right]
    have := hs i.succ
    simp [show ¬ n + 1 ≤ b i.succ by omega]
  rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Ne.symm he), ite_eq_right he, add_zero,
    Fin.val_succ, dropFirst]
  split <;> split <;> omega

theorem insert_hits (b : Board (n+1)) (hs : ∀ i, b i ≤ n) (h0 : b 0 = 0)
    (σ : Assignment n) (p : Fin (n+1)) :
    hits b (Perm.decomposeFin.symm (p,σ)) +
      (∑ i, if p = (σ i).succ then cell (dropFirst b) σ i else 0) = hits (dropFirst b) σ := by
  have hz : cell b (Perm.decomposeFin.symm (p,σ)) 0 = 0 := by
    rw [cell, h0, zero_add]
    exact ite_eq_right (not_le.mpr (Fin.isLt _))
  rw [hits, Fin.sum_univ_succ, hz, zero_add, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => insert_cell b hs σ p i

theorem drop_bound (b : Board (n+1)) (σ : Assignment n) (p : Fin (n+1)) :
    (∑ i, if p = (σ i).succ then cell (dropFirst b) σ i else 0) ≤ 1 := by
  by_cases he : ∃ i, p = (σ i).succ
  · obtain ⟨i,rfl⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [ite_eq_left rfl]
      unfold cell
      split <;> decide
    · exact fun j _ h => ite_eq_right (fun e => h (σ.injective ((Fin.succ_injective _) e.symm)))
  push Not at he
  simp [he]

theorem test_step (n t a b d : ℕ) (h : b+d = a) (hd : d ≤ 1) :
    test (n+1) (t+1) b = test (n+1) (t+1) a - d * test n t a := by
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp [← h]
  rw [← h, test, test, test, show t+1+(b+1)=t+1+b+1 by omega,
    Nat.choose_succ_succ', show t+(b+1)=t+1+b by omega, Nat.cast_add, Nat.cast_one]
  ring

theorem test_sum (b : Board (n+1)) (hs : ∀ i, b i ≤ n) (h0 : b 0 = 0)
    (σ : Assignment n) (t : ℕ) :
    (∑ p : Fin (n+1), test (n+1) (t+1) (hits b (Perm.decomposeFin.symm (p,σ)))) =
    ((t:ℝ)+1) * test n t (hits (dropFirst b) σ) := by
  let d (p : Fin (n+1)) := ∑ i, if p = (σ i).succ then cell (dropFirst b) σ i else 0
  let a := hits (dropFirst b) σ
  have he : ∑ p, d p = a := by
    unfold d
    rw [sum_comm]
    simp [a,hits]
  have hk (p : Fin (n+1)) : test (n+1) (t+1) (hits b (Perm.decomposeFin.symm (p,σ))) =
      test (n+1) (t+1) a - d p * test n t a :=
    test_step _ _ _ _ _ (insert_hits b hs h0 σ p) (drop_bound b σ p)
  simp only [hk, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, he, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  unfold test
  have := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.add_one_mul_choose_eq (t+a) n)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
  rw [show t+1+a=t+a+1 by omega]
  unfold a at *
  linarith

theorem remove_square (b : Board (n+1)) (hs : ∀ i, b i ≤ n) (h0 : b 0 = 0)
    (t : ℕ) :
    score b (test (n+1) (t+1)) = ((t:ℝ)+1) * score (dropFirst b) (test n t) := by
  unfold score
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, sum_comm, mul_sum]
  exact sum_congr rfl fun σ _ => test_sum b hs h0 σ t

theorem vacant (b : Board (n+1)) (h0 : b 0 = 0) :
    score b (test (n+1) 0) = 0 := by
  refine sum_eq_zero fun σ _ => ?_
  have he : cell b σ 0 = 0 := by
    rw [cell, h0, zero_add]
    exact ite_eq_right (not_le.mpr (Fin.isLt _))
  have hh : hits b σ ≤ n := by
    rw [hits, Fin.sum_univ_succ, he, zero_add]
    simpa using sum_le_sum (s := univ) (f := fun i : Fin n => cell b σ i.succ) (g := fun _ => 1)
      (fun _ _ => by unfold cell; split <;> decide)
  rw [test, zero_add, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end
end Rook
