import Mathlib.Data.List.Infix
import Mathlib.Data.List.Range
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace Overlap

abbrev Word := List Bool

/-- The middle word u can be empty. -/
def block (a : Bool) (u : Word) : Word := [a] ++ u ++ [a] ++ u ++ [a]

def Free (w : Word) : Prop := ∀ a u, ¬ List.IsInfix (block a u) w

theorem subfree {w v : Word} (h : Free w) (sub : List.IsInfix v w) : Free v :=
  fun a t ht => h a t (ht.trans sub)

theorem free_take {w : Word} (h : Free w) (i : ℕ) : Free (w.take i) :=
  subfree h (List.take_prefix i w).isInfix

theorem free_drop {w : Word} (h : Free w) (i : ℕ) : Free (w.drop i) :=
  subfree h (List.drop_suffix i w).isInfix

theorem block_length (a : Bool) (u : Word) : (block a u).length = 2*u.length + 3 := by
  simp only [block,List.length_append,List.length_cons,List.length_nil]
  omega

theorem block_reverse (a : Bool) (u : Word) :
    (block a u).reverse = block a u.reverse := by simp [block]

theorem free_reverse {w : Word} (h : Free w) : Free w.reverse := by
  intro a u hu
  apply h a u.reverse
  simpa only [block_reverse,List.reverse_reverse] using hu.reverse

theorem reverse_free {w : Word} : Free w.reverse ↔ Free w :=
  ⟨fun h => by simpa using free_reverse h,free_reverse⟩

theorem free_nil : Free [] := by
  intro a u hu
  have h := hu.length_le
  rw [block_length,List.length_nil] at h
  omega

/-- Look for a forbidden prefix, testing each possible middle length. -/
def headOK : Word → Bool
  | [] => true
  | a::w => (List.range (w.length/2)).all fun k =>
      let u := w.take k
      !(u ++ [a] ++ u ++ [a]).isPrefixOf w

theorem prefix_iff {w : Word} {a : Bool} :
    headOK (a::w) = true ↔ ∀ b v, ¬ List.IsPrefix (block b v) (a::w) := by
  rw [headOK,List.all_eq_true]
  constructor
  · intro h b v hv
    obtain ⟨t,e⟩ := hv
    simp only [block,List.append_assoc,List.nil_append,List.cons_append] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    specialize h v.length (List.mem_range.mpr (by simp; omega))
    simp only [List.take_left,Bool.not_eq_true'] at h
    apply Bool.eq_false_iff.mp h
    apply List.isPrefixOf_iff_prefix.mpr
    exact ⟨t,by simp⟩
  · intro h k _
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hk
    obtain ⟨t,e⟩ := List.isPrefixOf_iff_prefix.mp hk
    exact h a (w.take k) ⟨t,by simpa [block] using congrArg (List.cons a) e⟩

theorem cons_free {a : Bool} {w : Word} :
    Free (a::w) ↔ headOK (a::w) = true ∧ Free w := by
  rw [prefix_iff]
  exact ⟨fun h => ⟨fun b v hv => h b v hv.isInfix,
    fun b v hv => h b v (List.infix_cons_iff.mpr (Or.inr hv))⟩,
    fun ⟨h,h'⟩ b v hv => (List.infix_cons_iff.mp hv).elim (h b v) (h' b v)⟩

def check : Word → Bool
  | [] => true
  | a::w => headOK (a::w) && check w

theorem check_spec (w : Word) : check w = true ↔ Free w := by
  induction w with
  | nil => exact iff_of_true rfl free_nil
  | cons a w ih => rw [check,Bool.and_eq_true,ih,cons_free]

def ins (w : Word) (p : ℕ) (a : Bool) : Word := w.take p ++ a :: w.drop p

theorem ins_length (w : Word) (p : ℕ) (a : Bool) : (ins w p a).length = w.length + 1 := by
  simp [ins]
  omega

theorem ins_zero (w : Word) (a : Bool) : ins w 0 a = a::w := by simp [ins]

theorem ins_reverse {w : Word} {p : ℕ} (a : Bool) :
    (ins w p a).reverse = ins w.reverse (w.length-p) a := by
  simp [ins,List.reverse_take,List.reverse_drop]

end Overlap
