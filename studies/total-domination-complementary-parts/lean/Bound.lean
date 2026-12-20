import Partition

/-! The partition inequality allows arbitrary edges between different parts.
In the equality analysis a shared crossing edge is impossible. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V K : Type} [Fintype V] {G H : Graph V} {c : V → K}

theorem sum_limit (c : V → K) :
    ∑ i ∈ keys c, (#(part c i) + 2) = Fintype.card V + 2 * #(keys c) := by
  rw [sum_add_distrib,show ∑ i ∈ keys c, #(part c i) = #(@univ V _) from sum_card univ c]
  simp [mul_comm]

theorem Partners.budgets (p : Partners G H c) (g : G.Live) (h : H.Live) :
    budget G c + budget H c ≤ Fintype.card V + 2 * #(keys c) := by
  rw [budget,budget,← sum_add_distrib,← sum_limit]
  exact sum_le_sum (fun i hi => (p i hi).bound g h)

theorem Partners.bound (p : Partners G H c) (g : G.Live) (h : H.Live) :
    G.gamma + H.gamma ≤ Fintype.card V + 2 * #(keys c) :=
  (Nat.add_le_add (g.upper c) (h.upper c)).trans (p.budgets g h)

theorem Partners.parts (p : Partners G H c) (g : G.Live) (h : H.Live)
    (eq : G.gamma + H.gamma = Fintype.card V + 2 * #(keys c)) :
    G.gamma = budget G c ∧ H.gamma = budget H c ∧ ∀ i ∈ keys c, Tight G H (part c i) := by
  have := p.budgets g h
  have := g.upper c
  have := h.upper c
  refine ⟨by omega,by omega,?_⟩
  have y : budget G c + budget H c = Fintype.card V + 2 * #(keys c) := by omega
  rw [budget,budget,← sum_add_distrib,← sum_limit] at y
  exact (sum_eq_sum_iff_of_le (fun i hi => (p i hi).bound g h)).mp y

theorem Partners.no_shared (p : Partners G H c) (g : G.Live) (h : H.Live)
    (eq : G.gamma + H.gamma = Fintype.card V + 2 * #(keys c))
    {x y : V} (a : G.adj x y) (b : H.adj x y) : False := by
  obtain ⟨f,k,t⟩ := p.parts g h eq
  have i := key c x
  have j := key c y
  have u := in_own c x
  have v := in_own c y
  by_cases e : c x = c y
  · exact (p _ i).exclusive u (mem_part.mpr e.symm) a b
  · exact (t _ i).forbid (t _ j) (p _ i) (p _ j) g h
      (g.separated f i j e) (h.separated k i j e) u v a b

theorem Partners.closed (p : Partners G H c) (r : Shared G H c) (g : G.Live) (h : H.Live)
    (eq : G.gamma + H.gamma = Fintype.card V + 2 * #(keys c)) : Closed G c ∧ Closed H c := by
  constructor
  · intro x y a
    by_contra d
    exact p.no_shared g h eq a ((r _ _ d).mp a)
  · intro x y b
    by_contra d
    exact p.no_shared g h eq ((r _ _ d).mpr b) b

theorem delta_partners (G : Graph V) : Partners G G.delta G.degree := by
  intro i _ x u y v d
  have e := (mem_part.mp u).trans (mem_part.mp v).symm
  simp [Graph.delta,e,d]

theorem delta_shared (G : Graph V) : Shared G G.delta G.degree := by
  intro x y d
  have a : x ≠ y := fun e => d (congrArg G.degree e)
  simp [Graph.delta,d,a]

theorem keys_degree (G : Graph V) : #(keys G.degree) = G.k := by
  unfold Graph.k keys
  apply congrArg Finset.card
  ext i
  simp

theorem chen : Conjecture4 := by
  intro V inst G g h
  rw [← keys_degree]
  exact (delta_partners G).bound g h

end
end DeltaTotal
