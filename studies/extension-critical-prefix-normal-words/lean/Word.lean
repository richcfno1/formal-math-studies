import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace PN
open Finset
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

def digit (b : Bool) : ℕ := if b then 1 else 0

def seg (n s k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => s ≤ i.val ∧ i.val < s+k

variable {n : ℕ}

@[simp] theorem mem_seg {s k : ℕ} {i : Fin n} :
    i ∈ seg n s k ↔ s ≤ i.val ∧ i.val < s+k := by simp [seg]

def ones (w : Word n) (s k : ℕ) : ℕ := ∑ i ∈ seg n s k, digit (w i)

/-- A prefix dominates every factor of the same length in number of ones. -/
def Normal (w : Word n) : Prop :=
  ∀ s k : ℕ, s+k ≤ n → ones w s k ≤ ones w 0 k

def appendOne (w : Word n) : Word (n+1) := Fin.snoc w true

def Critical (w : Word n) : Prop := Normal w ∧ ¬ Normal (appendOne w)

theorem seg_card {s k : ℕ} (h : s+k ≤ n) : (seg n s k).card = k := by
  symm
  refine (card_range k).symm.trans ?_
  refine card_bij (fun j hj => ⟨s+j,by have := mem_range.mp hj; omega⟩) ?_ ?_ ?_
  · intro a ha
    simp only [mem_seg]
    have := mem_range.mp ha
    omega
  · intro a ha b hb he
    exact Nat.add_left_cancel (congrArg Fin.val he)
  · intro b hb
    rw [mem_seg] at hb
    exact ⟨b.val-s,mem_range.mpr (by omega),Fin.ext (by dsimp; omega)⟩

theorem ones_le (w : Word n) {s k : ℕ} (h : s+k ≤ n) : ones w s k ≤ k := by
  calc
    _ ≤ ∑ _i ∈ seg n s k, 1 := sum_le_sum fun i _ => by unfold digit; split <;> decide
    _ = _ := by simp [seg_card h]

theorem split (w : Word n) (s k l : ℕ) :
    ones w s (k+l) = ones w s k + ones w (s+k) l := by
  have e : seg n s (k+l) = seg n s k ∪ seg n (s+k) l := by
    ext i
    simp only [mem_seg,mem_union]
    omega
  have d : Disjoint (seg n s k) (seg n (s+k) l) := by
    simp only [disjoint_left,mem_seg]
    intros
    omega
  unfold ones
  rw [e,sum_union d]

theorem separated {w : Word n} :
    Normal w ↔ ∀ s k : ℕ, k ≤ s → s+k ≤ n → ones w s k ≤ ones w 0 k := by
  refine ⟨fun h s k _ => h s k,?_⟩
  intro h s k hsk
  by_cases he : k ≤ s
  · exact h s k he hsk
  have hs := h k s (by omega) (by omega)
  have eq := split w 0 k s
  rw [Nat.zero_add,Nat.add_comm k s,split,Nat.zero_add] at eq
  omega

theorem same_seg {w : Word n} {s k : ℕ} (h : s+k ≤ n) :
    ones (appendOne w) s k = ones w s k := by
  symm
  refine sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro b hb
    rw [mem_seg] at hb
    exact ⟨⟨b.val,by omega⟩,mem_seg.mpr hb,Fin.ext rfl⟩
  · simp [appendOne]

theorem tail_one (w : Word n) {s k : ℕ} (h : s+k = n) :
    ones (appendOne w) s (k+1) = ones w s k + 1 := by
  rw [split,h,same_seg (le_of_eq h)]
  have e : seg (n+1) n 1 = {Fin.last n} := by
    ext i
    simp only [mem_seg,mem_singleton,Fin.ext_iff,Fin.val_last]
    omega
  simp [ones,e,appendOne,digit]

theorem witness {w : Word n} (h : Critical w) :
    ∃ i : ℕ, i+i < n ∧ ones w (n-i) i = ones w 0 i ∧
      ones w 0 (i+1) = ones w 0 i := by
  have bad := mt separated.mpr h.2
  push Not at bad
  obtain ⟨s,k,hs,hk,v⟩ := bad
  have tot : s+k = n+1 := by
    by_contra! e
    rw [same_seg (by omega),same_seg (by omega)] at v
    exact (not_lt_of_ge (h.1 s k (by omega))) v
  cases k with
  | zero =>
    have e : seg (n+1) s 0 = ∅ := by ext; simp only [mem_seg,notMem_empty,iff_false]; omega
    simp [ones,e] at v
  | succ i =>
    rw [tail_one w (s := s) (k := i) (by omega),same_seg (by omega)] at v
    have r := h.1 s i (by omega)
    have d := split w 0 i 1
    refine ⟨i,by omega,?_,by omega⟩
    rw [show n-i=s by omega]
    omega

end
end PN
