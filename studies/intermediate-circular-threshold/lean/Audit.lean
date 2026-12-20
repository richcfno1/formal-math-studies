import Repetition

/-!
Public interface checks, core definition prints, and transitive axiom audits.
The first example expands the infimum, circumference quantifiers, rotations,
factors and least periods.
-/
open Repetition

example (n : ℕ) (hn : 2 ≤ n) :
    sInf {β : ℝ | 1 < β ∧ ∃ N : ℕ, ∀ L, N < L →
      ∃ w : List (Fin n), w.length = L ∧
        ∀ z, Conjugate w z →
          ∀ x, Factor x z → 0 < x.length →
            ∀ p, LeastPeriod x p → (x.length : ℝ) / p < β} =
      if n = 2 then 7 / 3 else if n = 3 then 7 / 4 else if n = 4 then 7 / 5
      else (n : ℝ) / ((n : ℝ) - 1) :=
  all_alphabets n hn

example : ∀ n : ℕ, 4 ≤ n → CRTI n = CRTW n ∧ CRTW n = RT n :=
  currie_mol_rampersad

#print Repetition.Word
#print Repetition.Period
#print Repetition.LeastPeriod
#print Repetition.Factor
#print Repetition.Conjugate
#print Repetition.LinearFree
#print Repetition.CircularFree
#print Repetition.LinearLength
#print Repetition.CircleLength
#print Repetition.Linear
#print Repetition.Weak
#print Repetition.Intermediate
#print Repetition.Strict
#print Repetition.PlusFree
#print Repetition.linearBounds
#print Repetition.weakBounds
#print Repetition.intermediateBounds
#print Repetition.RT
#print Repetition.CRTW
#print Repetition.CRTI
#print Repetition.ordinaryValue
#print Repetition.intermediateValue

#check Repetition.all_alphabets
#check Repetition.every_sufficiently_large_length
#check Repetition.strict_iff
#check Repetition.sharp_endpoint
#check Repetition.other_thresholds
#check Repetition.same_three
#check Repetition.currie_mol_rampersad
#check Repetition.binary

#print axioms Repetition.least_exists
#print axioms Repetition.least_test_iff
#print axioms Repetition.circle_length_iff
#print axioms Repetition.endpoint_length_iff
#print axioms Threshold.lower
#print axioms Intermediate.Binary.lower
#print axioms Intermediate.Binary.upper
#print axioms Intermediate.Ternary.upper
#print axioms Variable.Table.result
#print axioms Variable.Table.mini_result
#print axioms IGrid.from51
#print axioms Intermediate.constructed
#print axioms Repetition.necessary
#print axioms Repetition.endpoint
#print axioms Repetition.strict_iff
#print axioms Repetition.intermediateBounds_eq
#print axioms Repetition.intermediate_threshold
#print axioms Repetition.sharp_endpoint
#print axioms Repetition.all_alphabets
#print axioms Repetition.every_sufficiently_large_length
#print axioms Repetition.other_thresholds
#print axioms Repetition.same_three
#print axioms Repetition.currie_mol_rampersad
#print axioms Repetition.binary
