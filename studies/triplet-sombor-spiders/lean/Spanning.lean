import Trees

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G T : SimpleGraph V}

def spokes (G : SimpleGraph V) (o : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x=o ∨ y=o)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem forest (G : SimpleGraph V) (o : V) : (spokes G o).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro v w e
  rcases e.2 with rfl|rfl
  · apply not_reachable_of_neighborSet_right_eq_empty e.ne
    ext x
    simp only [mem_neighborSet,deleteEdges_adj,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
    rintro ⟨a,b⟩
    obtain rfl := a.2.resolve_left e.ne.symm
    exact b Sym2.eq_swap
  apply not_reachable_of_neighborSet_left_eq_empty e.ne
  ext x
  simp only [mem_neighborSet,deleteEdges_adj,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
  rintro ⟨a,b⟩
  obtain rfl := a.2.resolve_left e.ne
  exact b rfl

variable [Fintype V]

theorem extend (h : G.Connected) (o : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.degree o=G.degree o := by
  obtain ⟨T,a,b,c⟩ := h.exists_isTree_le_of_le_of_isAcyclic (H:=spokes G o) (fun _ _ e => e.1) (forest G o)
  refine ⟨T,b,c,?_⟩
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  congr 1
  ext v
  rw [mem_neighborFinset,mem_neighborFinset]
  exact ⟨fun e => b e,fun e => a ⟨e,Or.inl rfl⟩⟩

theorem tripleMono (a : T ≤ G) : triples T ⊆ triples G := by
  intro S p
  obtain ⟨u,w⟩ := onThree.mp p
  exact onThree.mpr ⟨u,w.mono (fun _ _ e => a e)⟩

theorem incident (t : T.IsTree) (s : 3 ≤ Fintype.card V) (x : V) :
    ∃ S ∈ triples T, x ∈ S := by
  by_cases b : 2 ≤ T.degree x
  · rw [← card_neighborFinset_eq_degree] at b
    obtain ⟨U,p,c⟩ := exists_subset_card_eq b
    exact ⟨_,join (onCenter.mpr ⟨p,c⟩),mem_insert_self _ _⟩
  obtain ⟨R,rfl⟩ := rootAt t x
  obtain ⟨z,k⟩ := card_pos.mp (R.activePos (by omega))
  obtain ⟨e,d⟩ := R.onActive.mp k
  rw [← card_neighborFinset_eq_degree] at d
  obtain ⟨w,l,j⟩ := exists_mem_ne d R.root
  refine ⟨_,join ((onCenter (x:=z) (U:={w,R.root})).mpr ⟨?_,by simp [j]⟩),?_⟩
  · exact insert_subset l (singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr e.symm))
  simp

theorem gainDegree (a : T ≤ G) : ∀ x, T.degree x ≤ G.degree x := by
  intro x
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  exact card_le_card (fun y p => (mem_neighborFinset _ _ _).mpr (a ((mem_neighborFinset _ _ _).mp p)))

theorem strict (a : T < G) (t : T.IsTree) (s : 3 ≤ Fintype.card V) : TSO T < TSO G := by
  have e : ∃ x y, G.Adj x y ∧ ¬T.Adj x y := by
    by_contra! r
    exact a.not_ge (fun {x y} => r x y)
  obtain ⟨x,y,p,q⟩ := e
  have j : T.degree x < G.degree x := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    refine card_lt_card ⟨fun _ v => (mem_neighborFinset _ _ _).mpr (a.le ((mem_neighborFinset _ _ _).mp v)),?_⟩
    exact fun k => q ((mem_neighborFinset _ _ _).mp (k ((mem_neighborFinset _ _ _).mpr p)))
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg (f:=mass G) (tripleMono a.le)
    (fun _ _ _ => Real.sqrt_nonneg _))
  have r (z : V) : (T.degree z:ℝ)^2 ≤ (G.degree z:ℝ)^2 := by gcongr; exact gainDegree a.le z
  apply sum_lt_sum (fun S _ => Real.sqrt_le_sqrt (sum_le_sum fun z _ => r z))
  obtain ⟨S,k,u⟩ := incident t s x
  refine ⟨S,k,Real.sqrt_lt_sqrt (by positivity) (sum_lt_sum (fun z _ => r z) ⟨x,u,?_⟩)⟩
  gcongr

end
end Spider
