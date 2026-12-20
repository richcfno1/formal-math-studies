import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace Leaf
open Polynomial Finset

/-- Coordinates indexed from zero. After index n−1, extension is by the value at
   zero, so the last cyclic difference uses the first vertex. -/
def row (n : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 3*x 0 - x (n-1) - x 1 else 2*x i - x (i-1) - x (i+1)

def Points (n : ℕ) := {x : ℕ → ℤ // (∀ i, n ≤ i → x i = x 0) ∧
    ∀ i, i < n → 0 ≤ row n x i}

def mass {n : ℕ} (c : Fin n → ℕ) := ∑ j, c j
def moment {n : ℕ} (c : Fin n → ℕ) := ∑ j, j.val * c j
def Vectors (n : ℕ) := {c : Fin n → ℕ // n ∣ moment c}

variable {n i : ℕ}

def entries (p : Points n) (i : Fin n) : ℕ := (row n p.1 i.val).toNat

theorem entries_row (p : Points n) (i : Fin n) :
    (entries p i : ℤ) = row n p.1 i.val := Int.toNat_of_nonneg (p.2.2 _ i.isLt)

def model (c : Fin n → ℕ) (s t : ℤ) (i : ℕ) : ℤ :=
  s + i*t + ∑ j : Fin n, (min i j.val : ℕ) * (c j : ℤ)

theorem zero (c : Fin n → ℕ) (s t : ℤ) : model c s t 0 = s := by simp [model]

theorem end_value (c : Fin n → ℕ) (s t : ℤ) (i : ℕ) (h : n ≤ i) :
    model c s t i = s + i*t + (moment c : ℤ) := by
  simp only [model,moment,Nat.cast_sum,Nat.cast_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [min_eq_right (j.isLt.le.trans h)]

theorem slope (c : Fin n → ℕ) (s t : ℤ) (i : ℕ) :
    model c s t (i+1) - model c s t i =
      t + ∑ j : Fin n, if i < j.val then (c j : ℤ) else 0 := by
  unfold model
  rw [add_sub_add_comm,← sum_sub_distrib]
  congr 1
  · push_cast
    ring
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j.val
  · rw [min_eq_left h,min_eq_left h.le,ite_eq_left h]
    push_cast
    ring
  rw [min_eq_right (by omega),min_eq_right (by omega),ite_eq_right h,sub_self]

theorem last (c : Fin n → ℕ) (s t : ℤ) (h : 0 < n) :
    model c s t n - model c s t (n-1) = t := by
  have e := slope c s t (n-1)
  rw [Nat.sub_add_cancel h] at e
  rw [e, sum_eq_zero,add_zero]
  intro j _
  rw [ite_eq_right (by have := j.isLt; omega)]

theorem inside (c : Fin n → ℕ) (s t : ℤ) (j : Fin n) (h : j.val ≠ 0) :
    row n (model c s t) j.val = (c j : ℤ) := by
  have g := slope c s t (j.val - 1)
  rw [Nat.sub_add_cancel (by omega)] at g
  have e : (∑ l : Fin n, if j.val-1 < l.val then (c l : ℤ) else 0) -
      (∑ l : Fin n, if j.val < l.val then (c l : ℤ) else 0) = c j := by
    rw [← sum_sub_distrib, Fintype.sum_eq_single j]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega),sub_zero]
    intro l ne
    have v : l.val ≠ j.val := fun a => ne (Fin.ext a)
    split_ifs <;> omega
  rw [row,ite_eq_right h]
  linarith [slope c s t j.val]

theorem origin (c : Fin n → ℕ) (s t : ℤ) (h : 0 < n)
    (q : (n:ℤ)*t + moment c = 0) :
    row n (model c s t) 0 = s - mass c + c ⟨0,h⟩ := by
  have f := end_value c s t n le_rfl
  have e : (∑ l : Fin n, (c l : ℤ)) -
      (∑ l : Fin n, if 0 < l.val then (c l : ℤ) else 0) = c ⟨0,h⟩ := by
    rw [← sum_sub_distrib, Fintype.sum_eq_single ⟨0,h⟩]
    · simp
    intro l ne
    rw [ite_eq_left (Nat.pos_of_ne_zero (fun u => ne (Fin.ext u))),sub_self]
  rw [row,ite_eq_left rfl,mass,Nat.cast_sum]
  linarith [last c s t h,slope c s t 0,zero c s t]
end Leaf
