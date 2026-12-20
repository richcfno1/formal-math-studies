import Strategy
import Peeling

namespace Critical
open Finset
noncomputable section

theorem witness_value : R 9 witness = 10 := by
  have e : contains (code witness) t10 = true := initial_eq ▸ root_check
  have u := v10 witness e (fun i => (witness_cap i).trans (by decide))
  exact u.2.antisymm (delayed u.1)

theorem counterexample : CriticalAt 9 10 witness :=
  ⟨witness_value,fun _ h => exclude v8 start_check h⟩

theorem strict_failure : weight witness = 9*(10+1) := witness_size

theorem conjecture1_false : ¬ Conjecture1 := by
  intro h
  have u := (h 14 9 10 witness (by decide) (by decide) counterexample).2.1
  rw [strict_failure] at u
  exact (lt_irrefl _ u)

theorem remaining_bounds {n k m : ℕ} {X : Pos n} (h : CriticalAt k m X) :
    k*m ≤ weight X ∧ (∀ i, X i ≤ m) := by
  refine ⟨?_,h.height⟩
  rw [← h.1]
  exact weight_lower k X

end
end Critical
