import LocalRigidity

/-! Orient a tight part with the sparse graph first. In the other graph
every vertex lies in a dominating pair. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {S : Finset V} {G H : Graph V} {x y : V}

structure Side (G H : Graph V) (S : Finset V) : Prop where
  sparse : Sparse G S
  inside : Inside H S
  high : G.cost S = #S
  low : H.cost S = 2

theorem Sparse.pair (s : Sparse G S) (q : Opposite G H S)
    (u : x ∈ S) (v : y ∈ S) (a : H.adj x y) : H.Covers S {x,y} := by
  intro z w
  by_cases r : z = x
  · subst z; exact ⟨y,by simp,a⟩
  by_cases t : z = y
  · subst z; exact ⟨x,by simp,H.symm a⟩
  rcases q.either w u r with m|m
  · rcases q.either w v t with n|n
    · exact False.elim (H.ne a (s _ w _ u _ v m n))
    · exact ⟨y,by simp,n⟩
  · exact ⟨x,by simp,m⟩

theorem Sparse.low (s : Sparse G S) (q : Opposite G H S)
    (a : Inside H S) (p : S.Nonempty) : H.cost S ≤ 2 := by
  obtain ⟨x,u⟩ := p
  obtain ⟨y,v,e⟩ := a _ u
  have := Graph.cost_le (s.pair q u v e)
  rwa [card_insert_of_notMem (by simp [H.ne e]),card_singleton] at this

theorem Tight.orient (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live)
    (s : Sparse G S) (a : Inside H S) : Side G H S := by
  have n := t.size g h
  have := s.low q a (card_pos.mp (by omega))
  have := g.bound S
  unfold Tight at t
  exact ⟨s,a,by omega,by omega⟩

theorem Tight.universal (t : Tight G H S) (g : G.Live) (h : H.Live)
    (p : Universal G S) : Side H G S := by
  have n := t.size g h
  have := p.low n
  have := h.bound S
  unfold Tight at t
  have e : H.cost S = #S := by omega
  refine ⟨fun _ _ _ v _ w => h.isolated_choice e v w,?_,e,by omega⟩
  obtain ⟨x,u,p⟩ := p
  intro y v
  by_cases d : x = y
  · subst y
    obtain ⟨z,w,e⟩ := exists_mem_notMem_of_card_lt_card (show #({x} : Finset V) < #S by
      rw [card_singleton]; omega)
    exact ⟨z,w,p z w (by intro f; exact e (by simp [f]))⟩
  exact ⟨x,u,G.symm (p _ v d)⟩

theorem Tight.sides (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live) :
    Side G H S ∨ Side H G S := by
  by_cases a : Universal G S
  · exact Or.inr (t.universal g h a)
  by_cases b : Universal H S
  · exact Or.inl (t.flip.universal h g b)
  rcases t.sparse q g h with s|s
  · exact Or.inl (t.orient q g h s (q.flip.inside a))
  · exact Or.inr (t.flip.orient q.flip h g s (q.inside b))

theorem Side.dense_choice (s : Side G H S) (q : Opposite G H S) (u : x ∈ S) :
    ∃ D : Finset V, H.Covers S D ∧ x ∈ D ∧ #D = H.cost S := by
  obtain ⟨y,v,e⟩ := s.inside _ u
  exact ⟨_,s.sparse.pair q u v e,by simp,by simp [s.low,H.ne e,card_insert_of_notMem]⟩

theorem Side.thin_choice (s : Side G H S) (g : G.Live) (u : x ∈ S) (a : G.adj x y) :
    ∃ D : Finset V, G.Covers S D ∧ y ∈ D ∧ #D = G.cost S := by
  obtain ⟨E,r,n⟩ := g.small (S.erase x)
  have q : G.Covers S (insert y E) := by
    intro z w
    by_cases p : z = x
    · exact ⟨y,by simp,p.symm ▸ a⟩
    obtain ⟨t,m,b⟩ := r z (mem_erase.mpr ⟨p,w⟩)
    exact ⟨t,mem_insert_of_mem m,b⟩
  refine ⟨_,q,mem_insert_self ..,le_antisymm ?_ (Graph.cost_le q)⟩
  rw [s.high]
  rw [card_erase_of_mem u] at n
  have := card_pos.mpr ⟨x,u⟩
  exact (card_insert_le _ _).trans (by omega)

end
end DeltaTotal
