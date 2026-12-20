import Witnesses

namespace Nullity

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem nonisolated (h : G.Connected) (n : 2 ≤ Fintype.card V) (x : V) :
    ∃ y, G.Adj x y := by
  obtain ⟨y,e⟩ := Fintype.exists_ne_of_one_lt_card n x
  obtain ⟨p,_⟩ := h.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (e rfl).elim
  | cons a _ => exact ⟨_,a⟩

omit [Fintype V] in
theorem inClique {C : Finset V} (h : G.IsClique C) :
    ∀ i j : C, G.Adj i j ↔ i ≠ j := by
  intro i j
  exact ⟨fun a e => a.ne (congrArg Subtype.val e),
    fun n => h i.property j.property (fun e => n (Subtype.ext e))⟩

theorem corrected (d : ∀ x, ∃ y, G.Adj x y) (p : Nonempty V) :
    2*eta G+2*G.cliqueNum+gamma G ≤ 2*Fintype.card V+2 := by
  obtain ⟨C,h,q⟩ := G.exists_isNClique_cliqueNum
  have t : 1 < C.card := by
    obtain ⟨x⟩ := p
    obtain ⟨y,a⟩ := d x
    have l : G.IsClique ({x,y} : Finset V) := by simp [a]
    have b := l.card_le_cliqueNum
    rw [Finset.card_pair a.ne] at b
    omega
  obtain ⟨a,ma,b,mb,e⟩ := Finset.one_lt_card.mp t
  let A := Finset.univ.filter (fun x => ¬G.Adj a x ∧ ¬G.Adj b x)
  obtain ⟨I,i,s,hit⟩ := stableSet G A
  have u : Hits G Finset.univ I := by
    intro x _
    obtain ⟨y,g⟩ := d x
    exact ⟨y,Finset.mem_univ _,g⟩
  obtain ⟨X,j,x,f,_,l⟩ := privateNeighbor hit
  obtain ⟨Y,_,y,g,m,w⟩ := privateNeighbor u
  let P : Pattern G C X := {
    c := Subtype.val, x := Subtype.val, y := f, clique := inClique h
    stable := fun r t => s _ (j r.property) _ (j t.property)
    witness := fun r t => by rw [adj_comm,l,eq_comm]
    a := ⟨a,ma⟩, b := ⟨b,mb⟩, different := fun h => e (congrArg Subtype.val h)
    left := fun r => (Finset.mem_filter.mp (i (j r.property))).2.1
    right := fun r => (Finset.mem_filter.mp (i (j r.property))).2.2 }
  let Q : Pattern G C Y := {
    c := Subtype.val, x := g, y := Subtype.val, clique := inClique h
    stable := fun r t => s _ (m r) _ (m t)
    witness := w
    a := ⟨a,ma⟩, b := ⟨b,mb⟩, different := fun h => e (congrArg Subtype.val h)
    left := fun r => (Finset.mem_filter.mp (i (m r))).2.1
    right := fun r => (Finset.mem_filter.mp (i (m r))).2.2 }
  have D : Dominates G ({a,b} ∪ (X ∪ Y) : Finset V) := by
    intro v
    right
    by_cases z : G.Adj a v
    · exact ⟨a,by simp,z.symm⟩
    by_cases k : G.Adj b v
    · exact ⟨b,by simp,k.symm⟩
    by_cases o : v ∈ I
    · obtain ⟨c,r,l⟩ := y v o
      exact ⟨c,by simp [r],l⟩
    obtain ⟨c,r,l⟩ := x v (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,k⟩,o⟩)
    exact ⟨c,by simp [r],l⟩
  have L := rankBound P
  have R := rankBound Q
  simp only [Fintype.card_coe] at L R
  have a1 := (domBound D).trans (Finset.card_union_le _ _)
  rw [Finset.card_pair e] at a1
  have := Finset.card_union_le X Y
  omega

theorem allConnected (h : G.Connected) (n : 2 ≤ Fintype.card V) :
    2*eta G+2*G.cliqueNum+gamma G ≤ 2*Fintype.card V+2 :=
  corrected (nonisolated h n) h.nonempty

end Nullity
