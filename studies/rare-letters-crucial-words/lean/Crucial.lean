import Crucial.Orientation
import Crucial.Witness
import Crucial.Sharp

namespace Crucial

/-- A forward-reading statement of all the properties of the counterexample. -/
theorem journal :
    witness.length = 188 ∧
    (∀ i p, ¬ Run witness 7 i p) ∧
    (∀ (x : Fin 4), x ∈ witness) ∧
    (∀ (x : Fin 4) (q : Nat),
      (∃ i, i+7*q = witness.length+1 ∧ Run (witness ++ [x]) 7 i q) ↔ q = width x) ∧
    (∀ i j, i < j → width i < width j) ∧
    (7 * width 3 = witness.length + 1) ∧
    (∀ i, i < 3 → witness.count i < 7*7) := by
  refine ⟨witness_length, free_forward.mp witness_free, fun x => (witness_strong.1 x).1,
    fun x q => completion_forward.symm.trans (witness_unique x q), ?_, ?_, ?_⟩
  · decide +kernel
  · rw [witness_length]; decide +kernel
  · decide +kernel

/-- The assertion fails both with and without internal power avoidance. -/
theorem refutation (regular : Bool) : ¬ Journal regular := by
  intro H
  apply H 7 (by decide) 4 witness _ witness_failure
  cases regular
  · exact witness_strong.1
  · exact witness_strong

/-- No exception is possible for k from 2 through 8 except at 7.
This bound on the length at 7 applies even without internal avoidance. -/
theorem sharp {n k : Nat} {w : Word n} (hk : 2 ≤ k) (hu : k ≤ 8)
    (h : Failure w k) : k = 7 ∧ 188 ≤ w.length := by
  obtain ⟨_,_,g,_⟩ := h
  obtain ⟨rfl,_⟩ := g.rigid hk hu
  exact ⟨rfl,g.bound⟩

theorem minimum :
    Strong witness 7 ∧ Failure witness 7 ∧
    ∀ (k : Nat), 2 ≤ k → ∀ (n : Nat) (w : Word n), Failure w k →
      7 < k ∨ (k = 7 ∧ witness.length ≤ w.length) := by
  refine ⟨witness_strong, witness_failure, ?_⟩
  intro k hk n w h
  cases Nat.lt_or_ge 7 k with
  | inl e => exact .inl e
  | inr e => rw [witness_length]; exact .inr (sharp hk (by omega) h)

end Crucial
