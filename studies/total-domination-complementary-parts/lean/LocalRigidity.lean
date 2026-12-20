import Pivot

/-! If the local sum is tight, one induced graph has maximum degree at most one. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {S : Finset V} {G H : Graph V} {x y z : V}

theorem unique_second {A : Finset V} (c : #A ≤ 2)
    (u : x ∈ A) (v : y ∈ A) (w : z ∈ A) (a : x ≠ y) (b : x ≠ z) : y = z := by
  by_contra d
  have s : ({x,y,z} : Finset V) ⊆ A := insert_subset u (insert_subset v (singleton_subset_iff.mpr w))
  have h := card_le_card s
  rw [card_insert_of_notMem (by simp [a,b]),card_insert_of_notMem (by simp [d]),card_singleton] at h
  omega

theorem Tight.size (t : Tight G H S) (g : G.Live) (h : H.Live) : 2 ≤ #S := by
  have := g.bound S
  have := h.bound S
  unfold Tight at t
  omega

theorem Graph.Live.isolated_choice (g : G.Live) (eq : G.cost S = #S)
    (v : y ∈ S) (w : z ∈ S) (a : G.adj x y) (b : G.adj x z) : y = z := by
  by_contra d
  have u : y ∈ G.hits S {x} := Graph.mem_hits.mpr ⟨v,x,by simp,G.symm a⟩
  have r : z ∈ G.hits S {x} := Graph.mem_hits.mpr ⟨w,x,by simp,G.symm b⟩
  have := second u r d
  have c := g.extend S {x}
  rw [card_singleton] at c
  omega

theorem Heavy.other (r : Heavy G S x) (y : V) :
    ∃ z ∈ S, y ≠ z ∧ G.adj x z := by
  obtain ⟨u,hu,v,hv,d,a,b⟩ := r
  by_cases e : y = u
  · exact ⟨v,hv,e.symm ▸ d,b⟩
  · exact ⟨u,hu,e,a⟩

theorem Tight.limited (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live)
    (u : x ∈ S) (a : G.adj x y) (b : H.adj x z) :
    #(overlap G H S x y z) ≤ 2 := by
  have := q.pivot g h u a b
  unfold Tight at t; omega

/-- For a heavy center, its two neighborhoods must be completely joined in G. -/
theorem Tight.joined (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live)
    (u : x ∈ S) (r : Heavy G S x) (v : y ∈ S) (w : z ∈ S)
    (a : G.adj x y) (b : H.adj x z) : G.adj y z := by
  have d : y ≠ z := by rintro rfl; exact q.exclusive u v a b
  by_contra no
  have yz := (q.either v w d).resolve_left no
  obtain ⟨y',v',d',a'⟩ := r.other y
  have m : y' ≠ z := by rintro rfl; exact q.exclusive u v' a' b
  have l := t.limited q g h u a' b
  have p := center u a' b
  have f : y ∈ overlap G H S x y' z := overlapH v a (H.symm yz)
  rcases q.either v' w m with e|e
  · exact d (unique_second l p f (overlapG w e b) (G.ne a) (H.ne b))
  · exact d' (unique_second l p f (overlapH v' a' (H.symm e)) (G.ne a) (G.ne a'))

theorem Tight.unique (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live)
    (u : x ∈ S) (r : Heavy G S x) (v : y ∈ S) (w : z ∈ S)
    (a : H.adj x y) (b : H.adj x z) : y = z := by
  obtain ⟨m,hm,_,c⟩ := r.other x
  have f := t.joined q g h u r hm v c a
  have k := t.joined q g h u r hm w c b
  exact unique_second (t.limited q g h u c a) (center u c a)
    (overlapG v f a) (overlapG w k b) (H.ne a) (H.ne b)

theorem Tight.sparse_other (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live)
    (u : x ∈ S) (r : Heavy G S x) : Sparse H S := by
  by_cases p : Universal G S
  · have := p.low (t.size g h)
    have := h.bound S
    have e : H.cost S = #S := by unfold Tight at t; omega
    exact fun _ _ _ v _ w => h.isolated_choice e v w
  obtain ⟨z,w,b⟩ := q.flip.inside p x u
  have all : ∀ y ∈ S, Heavy G S y := by
    intro y v
    by_cases e : y = x
    · exact e.symm ▸ r
    by_cases f : y = z
    · subst y
      obtain ⟨m,hm,n,hn,d,a,c⟩ := id r
      exact ⟨m,hm,n,hn,d,G.symm (t.joined q g h u r hm w a b),
        G.symm (t.joined q g h u r hn w c b)⟩
    have a := (q.either u v (Ne.symm e)).resolve_right (fun a => f (t.unique q g h u r v w a b))
    exact ⟨x,u,z,w,H.ne b,G.symm a,t.joined q g h u r v w a b⟩
  exact fun y v _ m _ n => t.unique q g h v (all y v) m n

theorem Tight.sparse (t : Tight G H S) (q : Opposite G H S) (g : G.Live) (h : H.Live) :
    Sparse G S ∨ Sparse H S := by
  by_cases a : ∃ x ∈ S, Heavy G S x
  · obtain ⟨_,u,r⟩ := a
    exact Or.inr (t.sparse_other q g h u r)
  · refine Or.inl ?_
    intro x u y v z w b c
    by_contra d
    exact a ⟨x,u,y,v,z,w,d,b,c⟩

end
end DeltaTotal
