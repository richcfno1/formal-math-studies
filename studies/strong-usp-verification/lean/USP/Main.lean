import USP.Hardness
import USP.Language

/-!
# Strong uniquely solvable puzzle verification is coNP-complete

Every output of the reduction is a rectangular table of distinct words,
even for no-instances and for malformed lists of triples. The final language
uses three permutations of the rows and exactly two hits in one column.
-/

namespace SUSP
open Cslib Cslib.Complexity

theorem compiled_valid (I : ThreeDMInstance) : Cert.valid (compilePuzzle I) := by
  unfold compilePuzzle
  simp only [reduce, write_spec, ← colList_len]
  exact Cert.valid_table (color_injective _ _) (rowList_nodup _) (colList_all _)

theorem compile_bad (I : ThreeDMInstance) :
    I ∈ ThreeDM ↔ compilePuzzle I ∈ Cert.bad := by
  rw [compile_correct]
  simp only [Cert.bad, Set.mem_ofPred_eq, compiled_valid, not_true_eq_false, false_or]

theorem compile_strong (I : ThreeDMInstance) :
    compilePuzzle I ∈ Cert.StrongUSP ↔ I ∉ ThreeDM := by
  rw [Cert.StrongUSP_eq, Set.mem_compl_iff, ← compile_bad]

theorem reduction_to_bad :
    PolyTimeReducible encThreeDM Cert.encTable ThreeDM Cert.bad :=
  ⟨compilePuzzle, compile_time, compile_bad⟩

theorem bad_complete : NPComplete Cert.encTable Cert.bad :=
  ⟨Cert.bad_mem_NP, fun {_} enc L hL =>
    (ThreeDM_npHard enc L hL).trans reduction_to_bad⟩

/-- Checking a given table for the strong USP property is coNP-complete. -/
theorem strongUSP_coNPComplete : coNPComplete Cert.encTable Cert.StrongUSP := by
  rw [Cert.StrongUSP_eq]
  exact bad_complete.compl

end SUSP
