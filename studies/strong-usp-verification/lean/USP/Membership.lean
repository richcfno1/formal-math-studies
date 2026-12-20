import USP.Certificate
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.PolyTime

/-!
# NP membership for certificates of failure of strong USP

Widths and entries are in unary. A witness consists of the actual triples of
words. Each projection is a permutation, so even on tables with repeated or
unequal-length words its encoded length is exactly five times that of the
encoded list of input words. Cslib handles certificate framing and padding.
-/

namespace SUSP.Cert

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def nonStrong : Set (ℕ × Table) := {p | ∃ w, check p.2 p.1 w = true}

def encTable : (ℕ × Table) ↪ List Bool := encProd encUnary (encList (encList encUnary))

abbrev encTriple : Triple ↪ List Bool :=
  encProd (encList encUnary) (encProd (encList encUnary) (encList encUnary))

/-! ## Correctness of the counting algorithm and certificate length -/

theorem isPerm_eq_count (u v : Table) :
    u.isPerm v = (u ++ v).all fun a =>
      decide (u.countP (fun b => b == a) = v.countP (fun b => b == a)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPerm_iff, List.perm_iff_count, List.all_eq_true,
    ← List.count_eq_countP]
  constructor
  · exact fun h a _ => decide_eq_true (h a)
  · intro h a
    by_cases ha : a ∈ u ++ v
    · exact of_decide_eq_true (h a ha)
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero.mpr ha.1, List.count_eq_zero.mpr ha.2]

theorem length_perm {α : Type} (e : α ↪ List Bool) {u v : List α}
    (h : u.Perm v) : (encList e u).length = (encList e v).length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [encList_cons, encList_cons, List.length_append, List.length_append, ih]
  | swap => simp only [encList_cons, List.length_append]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem length_projections (w : Witness) :
    (encList encTriple w).length =
      2 * (encList (encList encUnary) (w.map Prod.fst)).length +
      2 * (encList (encList encUnary) (w.map fun t => t.2.1)).length +
      (encList (encList encUnary) (w.map fun t => t.2.2)).length := by
  induction w with
  | nil => simp only [List.map_nil, encList_nil, List.length_nil]
  | cons t w ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_delimit,
      encTriple, length_encProd] at *
    omega

theorem encoded_witness_length {T : Table} {k : ℕ} {w : Witness}
    (h : check T k w = true) :
    (encList encTriple w).length = 5 * (encList (encList encUnary) T).length := by
  obtain ⟨ha, hb, hc, _⟩ := (check_iff _ _ _).mp h
  rw [length_projections, length_perm _ ha, length_perm _ hb, length_perm _ hc]
  omega

/-! ## Multi-tape Turing machine certificates -/

section
variable {β : Type} {encIn : β ↪ List Bool}

@[fun_prop]
theorem polytime_isPerm {u v : β → Table}
    (hu : ComputableInPolyTime u encIn (encList (encList encUnary)))
    (hv : ComputableInPolyTime v encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => (u x).isPerm (v x)) encIn encBool := by
  simp only [isPerm_eq_count]
  fun_prop

@[fun_prop]
theorem polytime_slotOK {t : β → Triple} {i : β → ℕ}
    (ht : ComputableInPolyTime t encIn encTriple)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => slotOK (t x) (i x)) encIn encBool := by
  simp only [slotOK, imp_iff_not_or]
  fun_prop

end

theorem polytime_check :
    ComputableInPolyTime (fun x : (ℕ × Table) × Witness => check x.1.2 x.1.1 x.2)
      (encProd encTable (encList encTriple)) encBool := by
  unfold encTable check rowOK different
  fun_prop

theorem nonStrong_mem_NP : nonStrong ∈ NP encTable := by
  let d := Decoder.list Decoder.unary
  refine mem_NP_of_check (p := 5 * Polynomial.X)
    (Decoder.list (Decoder.pair d (Decoder.pair d d))) polytime_check
    (fun _ w h => ⟨w, h⟩) ?_
  rintro ⟨k, T⟩ ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  simp only [encoded_witness_length hw, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, encTable, length_encProd]
  omega

end SUSP.Cert
