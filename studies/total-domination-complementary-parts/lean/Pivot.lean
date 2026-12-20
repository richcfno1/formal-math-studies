import Total

/-! Local estimates using two pairs, one in each graph. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {S : Finset V} {G H : Graph V} {x y z : V}

def Opposite (G H : Graph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.adj x y ↔ ¬ H.adj x y)
def Tight (G H : Graph V) (S : Finset V) := G.cost S + H.cost S = #S + 2
def Sparse (G : Graph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.adj x y → G.adj x z → y = z
def Inside (G : Graph V) (S : Finset V) := ∀ x ∈ S, ∃ y ∈ S, G.adj x y
def Universal (G : Graph V) (S : Finset V) :=
  ∃ x ∈ S, ∀ y ∈ S, x ≠ y → G.adj x y
def Heavy (G : Graph V) (S : Finset V) (x : V) :=
  ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G.adj x y ∧ G.adj x z

theorem Opposite.flip (q : Opposite G H S) : Opposite H G S := by
  intro x u y v d
  rw [q x u y v d,not_not]

theorem Tight.flip (t : Tight G H S) : Tight H G S := (add_comm ..).trans t

theorem Opposite.either (q : Opposite G H S) (u : x ∈ S) (v : y ∈ S) (d : x ≠ y) :
    G.adj x y ∨ H.adj x y := by rw [q x u y v d]; exact or_iff_not_imp_left.mpr not_not.mp

theorem Opposite.exclusive (q : Opposite G H S) (u : x ∈ S) (v : y ∈ S)
    (a : G.adj x y) : ¬ H.adj x y := (q x u y v (G.ne a)).mp a

theorem Opposite.inside (q : Opposite G H S) (p : ¬ Universal H S) : Inside G S := by
  intro x u
  by_contra a
  apply p
  refine ⟨x,u,?_⟩
  intro y v d
  exact (q.either u v d).resolve_left (fun b => a ⟨y,v,b⟩)

theorem Universal.low (p : Universal G S) (n : 2 ≤ #S) : G.cost S ≤ 2 := by
  obtain ⟨x,u,p⟩ := p
  obtain ⟨y,v,d⟩ := exists_mem_notMem_of_card_lt_card (show #({x} : Finset V) < #S by
    rw [card_singleton]; omega)
  have r : x ≠ y := fun e => d (by rw [← e]; simp)
  have a : G.Covers S {x,y} := by
    intro z hz
    by_cases h : x = z
    · subst z; exact ⟨y,by simp,p y v r⟩
    · exact ⟨x,by simp,G.symm (p _ hz h)⟩
  have := Graph.cost_le a
  rwa [card_insert_of_notMem (by simp [r]),card_singleton] at this

def overlap (G H : Graph V) (S : Finset V) (x y z : V) :=
  G.hits S {x,y} ∩ H.hits S {x,z}

theorem Opposite.pivot (q : Opposite G H S) (g : G.Live) (h : H.Live)
    (u : x ∈ S) (a : G.adj x y) (b : H.adj x z) :
    G.cost S + H.cost S + #(overlap G H S x y z) ≤ #S + 4 := by
  have cover : G.hits S {x,y} ∪ H.hits S {x,z} = S := by
    apply Subset.antisymm (union_subset (filter_subset ..) (filter_subset ..))
    intro t ht
    by_cases e : t = x
    · subst t
      exact mem_union_left _ (Graph.mem_hits.mpr ⟨u,y,by simp,a⟩)
    rcases q.either ht u e with f|f
    · exact mem_union_left _ (Graph.mem_hits.mpr ⟨ht,x,by simp,f⟩)
    · exact mem_union_right _ (Graph.mem_hits.mpr ⟨ht,x,by simp,f⟩)
  have m := card_union_add_card_inter (G.hits S {x,y}) (H.hits S {x,z})
  rw [cover] at m
  have l := g.extend S {x,y}
  have r := h.extend S {x,z}
  rw [card_insert_of_notMem (by simp [G.ne a]),card_singleton] at l
  rw [card_insert_of_notMem (by simp [H.ne b]),card_singleton] at r
  unfold overlap
  omega

theorem center (u : x ∈ S) (a : G.adj x y) (b : H.adj x z) :
    x ∈ overlap G H S x y z :=
  mem_inter.mpr ⟨Graph.mem_hits.mpr ⟨u,y,by simp,a⟩,Graph.mem_hits.mpr ⟨u,z,by simp,b⟩⟩

theorem overlapG {t : V} (u : t ∈ S) (a : G.adj y t) (b : H.adj x t) :
    t ∈ overlap G H S x y z :=
  mem_inter.mpr ⟨Graph.mem_hits.mpr ⟨u,y,by simp,G.symm a⟩,
    Graph.mem_hits.mpr ⟨u,x,by simp,H.symm b⟩⟩

theorem overlapH {t : V} (u : t ∈ S) (a : G.adj x t) (b : H.adj z t) :
    t ∈ overlap G H S x y z :=
  mem_inter.mpr ⟨Graph.mem_hits.mpr ⟨u,x,by simp,G.symm a⟩,
    Graph.mem_hits.mpr ⟨u,z,by simp,H.symm b⟩⟩

theorem second {A : Finset V} (u : x ∈ A) (v : y ∈ A) (d : x ≠ y) : 2 ≤ #A :=
  one_lt_card.mpr ⟨_,u,_,v,d⟩

theorem Opposite.bound (q : Opposite G H S) (g : G.Live) (h : H.Live) :
    G.cost S + H.cost S ≤ #S + 2 := by
  have r := g.bound S
  have t := h.bound S
  by_cases n : 2 ≤ #S
  · by_cases pg : Universal G S
    · have := pg.low n; omega
    by_cases ph : Universal H S
    · have := ph.low n; omega
    obtain ⟨x,u⟩ := card_pos.mp (show 0 < #S by omega)
    obtain ⟨y,v,a⟩ := q.inside ph x u
    obtain ⟨z,w,b⟩ := q.flip.inside pg x u
    have l := q.pivot g h u a b
    have p := center u a b
    have d : y ≠ z := by
      rintro rfl; exact q.exclusive u v a b
    rcases q.either v w d with e|e
    · have := second p (overlapG w e b) (H.ne b); omega
    · have := second p (overlapH v a (H.symm e)) (G.ne a); omega
  · omega

end
end DeltaTotal
