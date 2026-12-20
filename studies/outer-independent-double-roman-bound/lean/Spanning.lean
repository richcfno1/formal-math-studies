import Weight

namespace Roman

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G T : SimpleGraph V}

noncomputable def excess (G : SimpleGraph V) := G.edgeFinset.card+1-Fintype.card V
noncomputable def chords (G T : SimpleGraph V) := G.edgeFinset \ T.edgeFinset

theorem count (h : T ≤ G) (t : T.IsTree) : (chords G T).card=excess G := by
  rw [chords,Finset.card_sdiff_of_subset (edgeFinset_mono h)]
  unfold excess
  have := t.card_edgeFinset
  omega

theorem byColor (P : Parts G) (H : SimpleGraph V) (c : H.Coloring (Fin 2)) :
    4*gamma G ≤ 5*Fintype.card V+2*(chords G H).card := by
  obtain ⟨R,w,q⟩ := cover (chords G H) Finset.univ P.price P.small (by
    intro x y m
    have a : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp (Finset.mem_sdiff.mp m).1)
    exact ⟨a.ne,Finset.mem_univ _,Finset.mem_univ _⟩)
  have p (x y : V) (a : G.Adj x y) (u : x ∉ R) (v : y ∉ R) : c x ≠ c y := by
    by_cases b : H.Adj x y
    · exact c.map_rel' b
    have d : s(x,y) ∈ chords G H := by simp [chords,mem_edgeFinset,a,b]
    exact (v ((w x y d).resolve_left u)).elim
  let S : Plan G := ⟨P,c,R,p⟩
  have f : 4*gamma G+∑ x, (P.price x-1) ≤ 5*Fintype.card V+2*∑ x ∈ R, P.price x :=
    S.sumBound
  omega

theorem allConnected (h : G.Connected) (n : 3 ≤ Fintype.card V) :
    4*gamma G ≤ 5*Fintype.card V+2*excess G := by
  obtain ⟨P⟩ := partsExist h n
  obtain ⟨T,p,t⟩ := h.exists_isTree_le
  rw [← count p t]
  exact byColor P T t.coloringTwo

theorem route (h : T ≤ G) {x y : V} (p : T.Walk x y) {e : Sym2 V}
    (m : e ∈ (p.mapLe h).edges) : e ∈ T.edgeFinset := by
  induction p with
  | nil => simp [Walk.mapLe] at m
  | cons a p ih =>
    change e ∈ (Walk.cons (h a) (p.mapLe h)).edges at m
    rw [Walk.edges_cons,List.mem_cons] at m
    rcases m with rfl|m
    · exact mem_edgeFinset.mpr (T.mem_edgeSet.mpr a)
    exact ih m

theorem oneCycle (h : T ≤ G) (t : T.IsTree) {e : Sym2 V} (m : e ∈ chords G T) :
    ∃ C ∈ cycles G, C \ T.edgeFinset={e} := by
  induction e using Sym2.inductionOn with
  | mk x y =>
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
    have edge := G.mem_edgeSet.mp (mem_edgeFinset.mp a)
    obtain ⟨p,l,_⟩ := t.connected.exists_path_of_dist y x
    have z : (Walk.cons edge (p.mapLe h)).IsCycle :=
      (Walk.cons_isCycle_iff _ _).mpr ⟨l.mapLe h,fun q => b (route h p q)⟩
    refine ⟨_,cycleMem.mpr ⟨x,_,z,rfl⟩,?_⟩
    ext f
    rw [Finset.mem_sdiff,List.mem_toFinset,Walk.edges_cons,List.mem_cons,Finset.mem_singleton]
    exact ⟨fun d => d.1.resolve_right (fun r => d.2 (route h p r)),
      by rintro rfl; exact ⟨Or.inl rfl,b⟩⟩

theorem excess_le (h : G.Connected) : excess G ≤ (cycles G).card := by
  obtain ⟨T,p,t⟩ := h.exists_isTree_le
  have a (e : Sym2 V) : ∃ C, e ∈ chords G T → C ∈ cycles G ∧ C \ T.edgeFinset={e} := by
    by_cases m : e ∈ chords G T
    · obtain ⟨C,l,r⟩ := oneCycle p t m
      exact ⟨C,fun _ => ⟨l,r⟩⟩
    exact ⟨∅,fun b => (m b).elim⟩
  choose f u using a
  rw [← count p t]
  apply Finset.card_le_card_of_injOn f (fun x e => (u x e).1)
  intro x b y d e
  have z := (u x b).2
  rw [e,(u y d).2] at z
  simpa using z.symm

theorem allCycles (h : G.Connected) (n : 3 ≤ Fintype.card V) : Bound G :=
  (allConnected h n).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (excess_le h)) _)

end Roman
