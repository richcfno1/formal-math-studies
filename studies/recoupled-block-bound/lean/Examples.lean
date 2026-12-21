import Transfer

/-! # Permuting partners inside fibers of the two views -/

namespace BlockBound
open Finset
noncomputable section

variable {Ω I E : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype E]

/-- A permutation preserves the two active sets and both restricted hits. -/
def compatible (S C : Ω → Finset I) (π : Equiv.Perm (Ω × Ω)) : Prop :=
  ∀ p, C p.1 = C (π p).1 ∧ C p.2 = C (π p).2 ∧
    S p.1 ∩ C p.2 = S (π p).1 ∩ C p.2 ∧ S p.2 ∩ C p.1 = S (π p).2 ∩ C p.1

omit [Fintype I] in
theorem permute_right (S C : Ω → Finset I) (π : Equiv.Perm (Ω × Ω))
    (h : compatible S C π) :
    Admissible S C Prod.fst (fun p => (π p).2) := by
  intro f vis
  constructor
  · apply mean_equiv
    intro p
    exact vis p.1 _ _ (h p).2.1.symm (h p).2.2.2.symm
  calc
    _ = mean (fun p => f (π p).2 (π p).1) := by
      apply mean_equiv
      intro p
      exact vis (π p).2 _ _ (h p).1 (by rw [← (h p).2.1]; exact (h p).2.2.1)
    _ = mean (fun p : Ω × Ω => f p.2 p.1) := by
      unfold mean
      rw [Equiv.sum_comp π (fun p => f p.2 p.1)]
    _ = _ := (admissible_id S C f vis).2

omit [Fintype I] in
theorem diagonal_free (S : Ω → Finset I) :
    Admissible S (fun _ => ∅) (E := Ω × Ω) Prod.fst Prod.fst :=
  permute_right _ _ (Equiv.prodComm _ _) (by intro p; simp)

def bitLabel (b : Bool) : Finset Unit := if b then {()} else ∅
theorem bit_counts :
    let pair := fun p : Bool × Bool => bitLabel p.1 ∪ bitLabel p.2
    let same := fun p : Bool × Bool => bitLabel p.1 ∪ bitLabel p.1
    count pair ∅ = 1 ∧ count pair {()} = 3 ∧ count same ∅ = 2 ∧ count same {()} = 2 := by
  decide

/-- Independent binary summands versus a pairing of opposite bits. -/
theorem cap_two_sharp (c : ℝ) (h : c < 2) (hc : 1 ≤ c) :
    let bit := fun v : Bool => if v then (1 : ℝ) else 0
    mean (fun p : Bool × Bool => min (bit p.1 + bit p.2) c) <
    mean (fun p : Bool × Bool => min (bit p.1 + bit (!p.1)) 1) := by
  simp [mean,Fintype.sum_prod_type,min_eq_right (show c ≤ 1+1 by linarith),
    min_eq_left hc,min_eq_left (show 0 ≤ c from by linarith)]
  linarith

end
end BlockBound
