import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace IdealWidth
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type) := ι → ℕ

def wt (x : Vec ι) := ∑ i, x i
def cube (k : Vec ι) := Fintype.piFinset fun i => range (k i+1)
def layer (k : Vec ι) (r : ℕ) := (cube k).filter fun x => wt x = r
def centre (k : Vec ι) := (layer k (wt k / 2)).card

def Free (A : Finset (Vec ι)) := ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

def dims (k : Vec ι) := (univ.filter fun i => 0 < k i).card

variable {x y k : Vec ι} {r : ℕ}

theorem cube_iff : x ∈ cube k ↔ x ≤ k := by
  simp [cube,Pi.le_def,Nat.lt_succ_iff]

theorem layer_iff : x ∈ layer k r ↔ x ≤ k ∧ wt x = r := by
  rw [layer,mem_filter,cube_iff]

omit [DecidableEq ι] in
theorem wt_le (h : x ≤ y) : wt x ≤ wt y := sum_le_sum fun i _ => h i

omit [DecidableEq ι] in
theorem wt_strict (h : x ≤ y) (i : ι) (hi : x i < y i) : wt x < wt y :=
  sum_lt_sum (fun j _ => h j) ⟨i,mem_univ i,hi⟩

omit [DecidableEq ι] in
theorem wt_equal (h : x ≤ y) (he : wt x = wt y) : x = y := by
  funext i
  exact le_antisymm (h i) (le_of_not_gt fun ht => (wt_strict h i ht).ne he)

theorem free_layer (k : Vec ι) (r : ℕ) : Free (layer k r) := by
  intro x hx y hy h
  exact wt_equal h ((layer_iff.mp hx).2.trans (layer_iff.mp hy).2.symm)

theorem wt_update (x : Vec ι) (i : ι) (a : ℕ) :
    wt (Function.update x i a) + x i = wt x + a := by
  unfold wt
  have he : ∑ j ∈ univ.erase i, Function.update x i a j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [← add_sum_erase _ _ (mem_univ i),he,Function.update_self,
    ← add_sum_erase univ x (mem_univ i)]
  omega

theorem layer_exists (k : Vec ι) (hr : r ≤ wt k) : (layer k r).Nonempty := by
  induction r with
  | zero =>
    refine ⟨0,layer_iff.mpr ⟨fun _ => Nat.zero_le _,?_⟩⟩
    simp [wt]
  | succ r ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    obtain ⟨hle,he⟩ := layer_iff.mp hx
    have ha : ∃ i, x i < k i := by
      by_contra! hn
      have := wt_le (show k ≤ x from hn)
      omega
    obtain ⟨i,hi⟩ := ha
    refine ⟨Function.update x i (x i+1),layer_iff.mpr ⟨?_,?_⟩⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simpa using Nat.succ_le_of_lt hi
      · rw [Function.update_of_ne hj]
        exact hle j
    · have := wt_update x i (x i+1)
      omega

theorem centre_pos (k : Vec ι) : 0 < centre k :=
  card_pos.mpr (layer_exists k (Nat.div_le_self _ _))

end IdealWidth
