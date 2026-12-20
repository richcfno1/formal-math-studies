import Bound

/-! Classification of equality when both graphs retain the same edges
between parts, including the degree-based complement. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V K : Type} [Fintype V] {G H : Graph V} {c : V → K} {i : K}

def Matching (G : Graph V) (S : Finset V) := Inside G S ∧ Sparse G S

def Pattern (G H : Graph V) (c : V → K) :=
  Closed G c ∧ Closed H c ∧
    ∀ i ∈ keys c, Matching G (part c i) ∨ Matching H (part c i)

theorem Closed.two (p : Closed G c) (g : G.Live) (u : i ∈ keys c) :
    2 ≤ G.cost (part c i) := by
  obtain ⟨x,v⟩ := nonempty u
  obtain ⟨y,w,a⟩ := p.inside g i x v
  rcases g.two (second v w (G.ne a)) with r|r
  · exact r
  obtain ⟨z,b⟩ := r
  exact False.elim (G.loop z (b z (p.outside v (b _ v))))

theorem Closed.forced (p : Closed G c) (g : G.Live) (s : Sparse G (part c i)) :
    G.cost (part c i) = #(part c i) := by
  apply le_antisymm (g.bound _)
  obtain ⟨D,q,e⟩ := g.minimizer (part c i)
  rw [← e]
  apply card_le_card
  intro x u
  obtain ⟨y,v,a⟩ := p.inside g i _ u
  obtain ⟨z,w,b⟩ := q _ v
  have f := s _ v _ u _ (p.outside v b) (G.symm a) b
  rwa [f]

theorem Closed.local_tight (p : Closed G c) (r : Closed H c) (g : G.Live) (h : H.Live)
    (q : Opposite G H (part c i)) (u : i ∈ keys c) (s : Sparse G (part c i)) :
    Tight G H (part c i) := by
  have := p.forced g s
  have := r.two h u
  have := q.bound g h
  unfold Tight
  omega

theorem Partners.equality (p : Partners G H c) (r : Shared G H c) (g : G.Live) (h : H.Live) :
    G.gamma + H.gamma = Fintype.card V + 2 * #(keys c) ↔ Pattern G H c := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := p.closed r g h eq
    obtain ⟨_,_,t⟩ := p.parts g h eq
    refine ⟨a,b,?_⟩
    intro i u
    rcases (t i u).sparse (p i u) g h with s|s
    · exact Or.inl ⟨a.inside g _,s⟩
    · exact Or.inr ⟨b.inside h _,s⟩
  · rintro ⟨a,b,t⟩
    rw [a.exact g,b.exact h,budget,budget,← sum_add_distrib,← sum_limit]
    apply sum_congr rfl
    intro i u
    rcases t i u with s|s
    · exact a.local_tight b g h (p i u) u s.2
    · exact (b.local_tight a h g (p i u).flip u s.2).flip

theorem equality (g : G.Live) (h : G.delta.Live) :
    G.gamma + G.delta.gamma = Fintype.card V + 2 * G.k ↔
      Pattern G G.delta G.degree := by
  rw [← keys_degree]
  exact (delta_partners G).equality (delta_shared G) g h

end
end DeltaTotal
