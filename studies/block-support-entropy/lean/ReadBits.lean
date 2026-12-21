import Histories
import BitRate
import Prices
import ScalarBit

namespace BlockBound
open Finset
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq I]

def prefixSet (S : Ω → Finset I) (t : Finset I) (x : Ω) := S x ∩ t

def missing (S : Ω → Finset I) (i : I) (x : Ω) := decide (i ∉ S x)

theorem info_insert (S : Ω → Finset I) (t : Finset I) (i : I) :
    info (prefixSet S (insert i t)) =
      info (fun x => (prefixSet S t x, missing S i x)) := by
  apply info_same
  intro x y
  simp only [Prod.mk.injEq, missing, decide_eq_decide, not_iff_not, prefixSet]
  constructor
  · intro e
    have h := Finset.ext_iff.mp e
    simp only [mem_inter, mem_insert] at h
    exact ⟨by ext z; specialize h z; simp only [mem_inter]; tauto, by simpa using h i⟩
  · rintro ⟨e,g⟩
    ext z
    have h := Finset.ext_iff.mp e z
    simp only [mem_inter, mem_insert] at h ⊢
    by_cases p : z = i
    · subst z
      simpa using g
    tauto

omit [Fintype Ω] [Nonempty Ω] in
theorem missing_pair (S : Ω → Finset I) (i : I) (p : Ω × Ω) :
    missing (joinLabels S) i p = (missing S i p.1 && missing S i p.2) := by
  simp [missing, joinLabels, not_or]

omit [Fintype Ω] [Nonempty Ω] in
theorem history_refines (S : Ω → Finset I) (t : Finset I) (p q : Ω × Ω)
    (h : (prefixSet S t p.1,prefixSet S t p.2) = (prefixSet S t q.1,prefixSet S t q.2)) :
    prefixSet (joinLabels S) t p = prefixSet (joinLabels S) t q := by
  simp only [Prod.mk.injEq, prefixSet] at h
  simp only [prefixSet, joinLabels, union_inter_distrib_right, h.1, h.2]

omit [Nonempty Ω] in
theorem zero_info (S : Ω → Finset I) : info (prefixSet S ∅) = 0 := by
  simp [info, mean, count, prefixSet]

theorem prefix_gain (S : Ω → Finset I) (t : Finset I) (i : I) :
    mean (fun p : Ω × Ω =>
      Real.binEntropy (rate (prefixSet S t) (missing S i) p.1 *
        rate (prefixSet S t) (missing S i) p.2)) ≤
      info (prefixSet (joinLabels S) (insert i t)) - info (prefixSet (joinLabels S) t) := by
  let f := prefixSet S t
  let b := missing S i
  have e := refine_bit (fun p : Ω × Ω => (f p.1, f p.2))
    (prefixSet (joinLabels S) t) (fun p => b p.1 && b p.2) (history_refines S t)
  rw [rate_entropy] at e
  simp_rw [rate_mul f b] at e
  rw [info_insert]
  simp_rw [missing_pair]
  exact e

theorem input_rate (S : Ω → Finset I) (hs : Sparse S) (t : Finset I) (i : I) :
    1/2 ≤ mean (rate (prefixSet S t) (missing S i)) := by
  rw [rate_mean]
  convert mean_absent hs i using 1
  apply mean_equiv
  intro x
  by_cases h : i ∈ S x <;> simp [h, missing, absent]

theorem prefix_loss (S : Ω → Finset I) (hs : Sparse S) (t : Finset I) :
    info (prefixSet S t) - t.card * beta ≤ info (prefixSet (joinLabels S) t) := by
  induction t using Finset.induction_on with
  | empty => simp [zero_info]
  | @insert i t hi ih =>
    have h := (scalar_bit _ (rate_bounds _ _) (input_rate S hs t i)).trans (prefix_gain S t i)
    rw [← rate_entropy, ← info_insert] at h
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [h, ih]

theorem union_loss [Fintype I] (S : Ω → Finset I) (hs : Sparse S) :
    info S - Fintype.card I * beta ≤ info (joinLabels S) := by
  have e {T : Type} (f : T → Finset I) : prefixSet f univ = f := by
    funext x
    simp [prefixSet]
  simpa only [e, card_univ] using prefix_loss S hs univ

end BlockBound
