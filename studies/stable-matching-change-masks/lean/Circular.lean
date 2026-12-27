import Atoms
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Abel

/-! Cyclic reports realize a color simplex. -/
namespace Marriage

open Finset

variable {n : ℕ} [NeZero n] {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Equiv.Perm (Fin n)} {X : Fin n → Fin n → K} {u : K}

def forward (p : Equiv.Perm (Fin n)) (i j : Fin n) := (j - p i).val

def reverse (p : Equiv.Perm (Fin n)) (j i : Fin n) := n - (j - p i).val

theorem circular_strict (p : Equiv.Perm (Fin n)) : Strict (forward p) ∧ Strict (reverse p) := by
  constructor
  · intro i j k eq
    exact sub_left_injective (show j-p i = k-p i from Fin.ext eq)
  intro j i k eq
  apply p.injective
  unfold reverse at eq
  exact sub_right_injective (show j-p i = j-p k from Fin.ext (by omega))

def colors (p : Equiv.Perm (Fin n)) (f : Fin n → K) (i j : Fin n) := f (j - p i)

def across (p : Equiv.Perm (Fin n)) (i : Fin n) : Equiv.Perm (Fin n) where
  toFun s := p i + s
  invFun j := j - p i
  left_inv := fun s => by simp
  right_inv := fun j => by simp

def down (p : Equiv.Perm (Fin n)) (j : Fin n) : Equiv.Perm (Fin n) where
  toFun s := p.symm (j-s)
  invFun i := j - p i
  left_inv := fun s => by simp
  right_inv := fun i => by simp

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem across_sum (p : Equiv.Perm (Fin n)) (i : Fin n) (f : Fin n → K) :
    ∑ j, f j = ∑ s, f (p i + s) := (Equiv.sum_comp (across p i) f).symm

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem down_sum (p : Equiv.Perm (Fin n)) (j : Fin n) (f : Fin n → K) :
    ∑ i, f i = ∑ s, f (p.symm (j-s)) := (Equiv.sum_comp (down p j) f).symm

def band (x : Fin n → K) (k : ℕ) := ∑ s, if s.val < k then x s else 0

def rline (p : Equiv.Perm (Fin n)) (X : Fin n → Fin n → K) (i s : Fin n) :=
  X i (p i + s)

def cline (p : Equiv.Perm (Fin n)) (X : Fin n → Fin n → K) (j s : Fin n) :=
  X (p.symm (j-s)) j

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem readings (hc : ∀ j, ∑ i, X i j = u) (i j : Fin n) (p : Equiv.Perm (Fin n)) :
    slack (forward p) (reverse p) X u i j =
      band (rline p X i) (j-p i).val - band (cline p X j) (j-p i).val := by
  have hl : pre (forward p i) (X i) j = band (rline p X i) (j-p i).val := by
    rw [pre,across_sum p i]
    simp [forward,band,rline,add_sub_cancel_left]
  have hr : pre (reverse p j) (col X j) i + X i j + band (cline p X j) (j-p i).val = u := by
    rw [pre, down_sum p j,← hc j, down_sum p j (fun a => X a j)]
    have single : X i j = ∑ s : Fin n, if s = j-p i then cline p X j s else 0 := by simp [cline]
    rw [single,band,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have flip : reverse p j (p.symm (j-s)) < reverse p j i ↔ (j-p i).val < s.val := by
      simp [reverse]
      omega
    simp only [flip, col, cline]
    rcases lt_trichotomy s.val (j-p i).val with e|e|e
    · simp [e,e.not_gt,show s ≠ j-p i from fun h => e.ne (congrArg Fin.val h)]
    · simp [Fin.ext e]
    · simp [e,e.not_gt,show s ≠ j-p i from fun h => e.ne (congrArg Fin.val h.symm)]
  rw [slack,hl]
  rw [← hr]
  abel

end Marriage
