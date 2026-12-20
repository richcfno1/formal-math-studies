import AllGraphs

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem cover (h : G.Connected) (x : V) (S : Finset V) (a : x ∈ S)
    (p : ∀ u ∈ S, G.neighborFinset u ⊆ S) : S=univ := by
  have w {u v : V} (b : u ∈ S) (t : G.Walk u v) : v ∈ S := by
    induction t with
    | nil => exact b
    | cons e _ ih => exact ih (p _ b ((mem_neighborFinset _ _ _).mpr e))
  exact eq_univ_of_forall (fun y => (h.preconnected x y).elim (w a))

theorem cycleDegrees (h : G.Connected) (c : ¬G.IsTree) (d : ∀ x, G.degree x ≤ 2) :
    ∀ x, G.degree x=2 := by
  have j := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at j
  intro x
  by_contra p
  have k : (∑ y, G.degree y) < ∑ _ : V, 2 :=
    sum_lt_sum (fun y _ => d y) ⟨x,mem_univ _,lt_of_le_of_ne (d x) p⟩
  rw [sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul] at k
  apply c
  exact degreeTree h (by rw [sum_degrees_eq_twice_card_edges]; omega)

theorem cycleTriangle (h : G.Connected) (m : 4 ≤ Fintype.card V) (d : ∀ x, G.degree x=2) :
    NoTriangle G := by
  have r {x y z : V} (a : G.Adj x y) (b : G.Adj x z) (u : y ≠ z) :
      G.neighborFinset x={y,z} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ((mem_neighborFinset _ _ _).mpr a)
        (singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr b))
    simp [d,u]
  intro x y z a b c
  have k : ({x,y,z} : Finset V)=univ := by
    apply cover h x _ (by simp)
    intro u j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl
    · rw [r a c.symm b.ne]
      simp
    · rw [r a.symm b c.ne.symm]
      simp
    rw [r c b.symm a.ne]
    simp
  have v : ({x,y,z} : Finset V).card = 3 := card_eq_three.mpr ⟨x,y,z,a.ne,c.ne.symm,b.ne,rfl⟩
  rw [k,card_univ] at v
  omega

theorem cycleValue (h : G.Connected) (m : 4 ≤ Fintype.card V)
    (d : ∀ x, G.degree x=2) : TSO G = Fintype.card V * base := by
  rw [wedges (cycleTriangle h m d)]
  have e (x : V) : (∑ U ∈ pairs G x, mass G (insert x U))=base := by
    have t : (G.neighborFinset x).card=2 := by rw [card_neighborFinset_eq_degree,d]
    have k := powersetCard_self (G.neighborFinset x)
    rw [t] at k
    rw [pairs,k,sum_singleton]
    obtain ⟨y,z,i,l⟩ := card_eq_two.mp t
    have a : G.Adj x y := (mem_neighborFinset _ _ _).mp (l.symm ▸ mem_insert_self _ _)
    have b : G.Adj x z := (mem_neighborFinset _ _ _).mp (l.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [l,price a b i,d,d,d,tailBase.1]
  simp only [e,sum_const,nsmul_eq_mul,card_univ]

theorem connectedSecond (h : G.Connected) (s : 6 ≤ Fintype.card V)
    (p : ¬Nonempty (G ≃g pathGraph (Fintype.card V))) :
    TSO (F (Fintype.card V) 3) ≤ TSO G ∧
    (TSO G = TSO (F (Fintype.card V) 3) ↔ Nonempty (G ≃g F (Fintype.card V) 3)) := by
  by_cases c : G.IsTree
  · exact nonpath c s p
  have k : TSO (F (Fintype.card V) 3) < TSO G := by
    by_cases t : ∀ x, G.degree x ≤ 2
    · rw [cycleValue h (by omega) (cycleDegrees h c t),value (by decide) (by omega)]
      linarith [valueThree (Fintype.card V),baseBounds]
    push Not at t
    obtain ⟨x,d⟩ := t
    obtain ⟨T,a,b,e⟩ := extend h x
    have j : TSO (F (Fintype.card V) 3) ≤ TSO T := by
      by_cases z : G.degree x=3
      · have r := (rootedBound b x (by omega) (by omega)).1
        rw [e,z] at r
        exact r
      rw [value (by decide) (by omega)]
      exact (uniform b s x (by omega)).le
    exact j.trans_lt (strict (lt_of_le_of_ne a (fun r => c (r ▸ b))) b (by omega))
  exact ⟨k.le,fun z => (k.ne z.symm).elim,fun ⟨i⟩ =>
    (c (i.isTree_iff.mpr (Model.modelTree (by decide) (by omega)))).elim⟩

end
end Spider
