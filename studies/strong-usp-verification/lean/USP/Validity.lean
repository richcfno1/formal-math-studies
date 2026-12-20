import USP.Membership

/-!
# Valid numeric inputs and the language of strong USPs

We require equal row widths, three allowed symbols and distinct rows. A
malformed input is outside the strong USP language regardless of whether
it has a matching certificate. The empty witness suffices to reject it.
-/

namespace SUSP.Cert

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def valid (p : ℕ × Table) : Prop :=
  p.2.Nodup ∧ ∀ row ∈ p.2, row.length = p.1 ∧ ∀ d ∈ row, d < 3

def bad : Set (ℕ × Table) := {p | ¬ valid p ∨ p ∈ nonStrong}

variable {R C : Type} {p : R → C → Family}

theorem valid_table (hp : Function.Injective p) {rows : List R} {cols : List C}
    (hn : rows.Nodup) (hc : ∀ j, j ∈ cols) :
    valid (cols.length, table p rows cols) :=
  ⟨hn.map (word_injective hp hc), table_valid p rows cols⟩

theorem bad_compl_table_iff (hp : Function.Injective p) {rows : List R} {cols : List C}
    (hn : rows.Nodup) (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols) :
    (cols.length, table p rows cols) ∈ badᶜ ↔ Strong p := by
  have h := valid_table hp hn hc
  simp only [Set.mem_compl_iff, bad, Set.mem_ofPred_eq, nonStrong,
    ← certificate_iff hp hn hr hc, h, not_true_eq_false, false_or, not_not]

def validCheck (x : ℕ × Table) : Bool :=
  (x.2.all fun a => decide (x.2.countP (fun b => b == a) = 1)) &&
  (x.2.all fun row => decide (row.length = x.1) && row.all (fun d => decide (d < 3)))

theorem validCheck_iff (x : ℕ × Table) : validCheck x = true ↔ valid x := by
  simp only [validCheck, valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.nodup_iff_count_eq_one, List.count_eq_countP]

theorem polytime_validCheck : ComputableInPolyTime validCheck encTable encBool := by
  unfold validCheck encTable
  fun_prop

def badCheck (x : (ℕ × Table) × Witness) : Bool :=
  !(validCheck x.1) || check x.1.2 x.1.1 x.2

theorem badCheck_iff (x : ℕ × Table) (w : Witness) :
    badCheck (x, w) = true ↔ ¬ valid x ∨ check x.2 x.1 w = true := by
  simp only [badCheck, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    validCheck_iff]

theorem polytime_badCheck :
    ComputableInPolyTime badCheck (encProd encTable (encList encTriple)) encBool :=
  bool_or' (bool_not.comp (polytime_validCheck.comp (fst encTable (encList encTriple))))
    polytime_check

theorem bad_mem_NP : bad ∈ NP encTable := by
  let d := Decoder.list Decoder.unary
  refine mem_NP_of_check (p := 5 * Polynomial.X)
    (Decoder.list (Decoder.pair d (Decoder.pair d d))) polytime_badCheck ?_ ?_
  · intro x w h
    exact ((badCheck_iff x w).mp h).imp_right fun hw => ⟨w, hw⟩
  · rintro ⟨k, T⟩ (hv | ⟨w, hw⟩)
    · refine ⟨[], (badCheck_iff _ _).mpr (.inl hv), ?_⟩
      simp only [encList_nil, List.length_nil, Nat.zero_le]
    · refine ⟨w, (badCheck_iff _ _).mpr (.inr hw), ?_⟩
      simp only [encoded_witness_length hw, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, encTable, length_encProd]
      omega

theorem bad_compl_mem_coNP : badᶜ ∈ coNP encTable :=
  mem_coNP.mpr (by rw [compl_compl]; exact bad_mem_NP)

end SUSP.Cert
