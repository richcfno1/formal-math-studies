import Orientation

/-! Equality forces disjoint optimal covers. An edge shared by both graphs
cannot cross a pair of tight parts in that situation. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {S T : Finset V} {G H : Graph V}

def Separated (G : Graph V) (S T : Finset V) :=
  G.cost S + G.cost T ≤ G.cost (S ∪ T)

theorem Separated.swap (p : Separated G S T) : Separated G T S := by
  unfold Separated at *
  rwa [add_comm,union_comm]

theorem Separated.no_common (p : Separated G S T) {x : V}
    (a : ∃ D : Finset V, G.Covers S D ∧ x ∈ D ∧ #D = G.cost S)
    (b : ∃ D : Finset V, G.Covers T D ∧ x ∈ D ∧ #D = G.cost T) : False := by
  obtain ⟨D,q,u,r⟩ := a
  obtain ⟨E,f,v,h⟩ := b
  have m := Graph.cost_le (q.union f)
  have n := card_union_add_card_inter D E
  have t : 0 < #(D ∩ E) := card_pos.mpr ⟨x,mem_inter.mpr ⟨u,v⟩⟩
  unfold Separated at p
  omega

variable {x y : V}

theorem Side.cross_cover (s : Side G H S) (q : Opposite G H S) (g : G.Live)
    (r : Side G H T) (p : Separated G S T) (u : x ∈ S) (v : y ∈ T)
    (a : G.adj x y) (b : H.adj x y) : H.Covers S {x,y} := by
  intro z w
  by_cases e : z = x
  · exact ⟨y,by simp,e.symm ▸ b⟩
  refine ⟨x,by simp,(q.either w u e).resolve_left ?_⟩
  intro d
  exact p.no_common (s.thin_choice g w d) (r.thin_choice g v (G.symm a))

theorem Side.incompatible (s : Side G H S) (r : Side G H T)
    (q : Opposite G H S) (o : Opposite G H T) (g : G.Live)
    (p : Separated G S T) (l : Separated H S T) (u : x ∈ S) (v : y ∈ T)
    (a : G.adj x y) (b : H.adj x y) : False := by
  have i := s.cross_cover q g r p u v a b
  have j := r.cross_cover o g s p.swap v u (G.symm a) (H.symm b)
  rw [pair_comm] at j
  have z := Graph.cost_le (i.union j)
  rw [union_self,card_insert_of_notMem (by simp [G.ne a]),card_singleton] at z
  unfold Separated at l
  rw [s.low,r.low] at l
  omega

theorem Tight.forbid (s : Tight G H S) (r : Tight G H T)
    (q : Opposite G H S) (o : Opposite G H T) (g : G.Live) (h : H.Live)
    (p : Separated G S T) (l : Separated H S T) (u : x ∈ S) (v : y ∈ T)
    (a : G.adj x y) (b : H.adj x y) : False := by
  rcases s.sides q g h with i|i <;> rcases r.sides o g h with j|j
  · exact i.incompatible j q o g p l u v a b
  · exact p.no_common (i.thin_choice g u a) (j.dense_choice o.flip v)
  · exact l.no_common (i.thin_choice h u b) (j.dense_choice o v)
  · exact i.incompatible j q.flip o.flip h l p u v b a

end
end DeltaTotal
