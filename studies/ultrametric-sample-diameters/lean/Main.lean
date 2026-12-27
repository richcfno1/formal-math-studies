import UTLower
import UTRank
import UTIso

/-! # Factorial ambiguity for diameter laws and a separating observation -/

namespace TreeD

theorem worst_case {n : ℕ} (hn : 1 < n) :
    (∀ x : Ranked n, ambiguity x ≤ (n-2).factorial) ∧
    (∃ x : Ranked n, n.factorial ≤ ambiguity x * 16^n) :=
  ⟨fun x => upper x hn,lower hn⟩

def feasible (s : Stock) : Schedule → Bool
  | [] => true
  | p::T => decide (0 < p.1 ∧ p.1 ≤ p.2 ∧ takeA p ≤ s p.1 ∧ takeB p ≤ s p.2) &&
      feasible (step s p) T

theorem feasible_legal {s : Stock} {T : Schedule} (h : feasible s T = true) : legal s T := by
  induction T generalizing s with
  | nil => trivial
  | cons p T ih =>
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2⟩,ih h.2⟩

theorem outside {n z : ℕ} (hz : n < z) {s : Stock} {T : Schedule}
    (hs : ∀ p ∈ T, p.1+p.2 ≤ n) : endStock s T z = s z := by
  induction T generalizing s with
  | nil => rfl
  | cons p T ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hs
    rw [endStock,ih ht]
    unfold step
    split_ifs <;> omega

theorem certify {n : ℕ} {T : Schedule} (hl : T.length + 1 = n)
    (h : feasible blank T = true)
    (hs : ∀ p ∈ T, p.1+p.2 ≤ n)
    (hf : ∀ z : Fin (n+1), endStock blank T z.val = stack n 1 z.val) :
    Complete n T := by
  refine ⟨hl,feasible_legal h,?_,hs⟩
  funext z
  by_cases hz : z ≤ n
  · exact hf ⟨z,by omega⟩
  rw [outside (by omega) hs]
  simp [stack,blank,show z ≠ n by omega]

theorem collision_five :
    ∃ x : Ranked 5, ambiguity x = 2 ∧
      x.schedule = [(1,1),(1,1),(1,2),(2,3)] := by
  let T : Schedule := [(1,1),(1,1),(1,2),(2,3)]
  have hc : Complete 5 T := by
    apply certify rfl <;> decide
  obtain ⟨D,hD⟩ := realization hc
  refine ⟨⟨T,D,hc,hD⟩,?_,rfl⟩
  rw [formula]
  exact show weight blank T = 2 by decide

def nineA : Schedule := [(1,1),(1,1),(1,1),(1,1),(2,2),(1,4),(2,2),(4,5)]
def nineB : Schedule := [(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(1,4),(4,5)]

/-- Equal pair-distance counts can conceal different triple-diameter laws.
Here the sizes used across all ranks agree as multisets as well. -/
theorem pair_insufficient :
    ∃ x y : Ranked 9, jumps x.schedule 2 = jumps y.schedule 2 ∧
      jumps x.schedule 3 ≠ jumps y.schedule 3 ∧
      ambiguity x = 6 ∧ ambiguity y = 12 := by
  have ha : Complete 9 nineA := by apply certify rfl <;> decide
  have hb : Complete 9 nineB := by apply certify rfl <;> decide
  obtain ⟨D,hd⟩ := realization ha
  obtain ⟨E,he⟩ := realization hb
  refine ⟨⟨nineA,D,ha,hd⟩,⟨nineB,E,hb,he⟩,?_⟩
  rw [formula,formula]
  change jumps nineA 2 = jumps nineB 2 ∧ jumps nineA 3 ≠ jumps nineB 3 ∧
      weight blank nineA = 6 ∧ weight blank nineB = 12
  simp only [jumps,pair_count,triple_count]
  decide

end TreeD
