import Payment

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
local notation "N" => Fintype.card V

variable {A : Finset V}

theorem leftNeighbors (h : CompleteParts G A) (p : x ∈ A) :
    G.neighborFinset x = Aᶜ := by
  ext y
  simp [h x y,p]

theorem rightNeighbors (h : CompleteParts G A) (p : x ∉ A) :
    G.neighborFinset x = A := by
  ext y
  simp [h x y,p]

theorem fromLeft (h : CompleteParts G A) (p : x ∈ A) :
    G.degree x = N - A.card := by
  rw [←card_neighborFinset_eq_degree,leftNeighbors h p,card_compl]

theorem fromRight (h : CompleteParts G A) (p : x ∉ A) :
    G.degree x = A.card := by
  rw [←card_neighborFinset_eq_degree,rightNeighbors h p]

theorem bipartiteTight (h : Balanced G) : Tight G N := by
  obtain ⟨A,a,p⟩ := h
  intro u v d
  rcases (p u v).mp d with ⟨s,t⟩|⟨s,t⟩
  · exact Or.inr ⟨(fromRight p t).trans a,by rw [fromLeft p s,a]⟩
  exact Or.inl ⟨(fromRight p s).trans a,by rw [fromLeft p t,a]⟩

theorem bipartiteFree (h : Balanced G) : NoTriangle G := by
  obtain ⟨A,_,p⟩ := h
  intro x y z a b c
  have d := (p x y).mp a
  have e := (p y z).mp b
  have f := (p z x).mp c
  rcases d with ⟨u,v⟩|⟨u,v⟩ <;> rcases e with ⟨j,k⟩|⟨j,k⟩ <;>
    rcases f with ⟨l,r⟩|⟨l,r⟩ <;> contradiction

theorem bipartiteConnected (n : 4 ≤ N) (h : Balanced G) : G.Connected := by
  obtain ⟨A,c,p⟩ := h
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,b⟩ := card_pos.mp (show 0 < Aᶜ.card by rw [card_compl]; omega)
  have j := mem_compl.mp b
  have d := (p x y).mpr (Or.inl ⟨a,j⟩)
  have r (u : V) : G.Reachable x u := by
    by_cases e : u ∈ A
    · exact d.reachable.trans ((p y u).mpr (Or.inr ⟨j,e⟩)).reachable
    exact ((p x u).mpr (Or.inl ⟨a,e⟩)).reachable
  have : Nonempty V := ⟨x⟩
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

def across (A : Finset V) : SimpleGraph V where
  Adj x y := (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)
  symm := by
    constructor
    intro x y p
    rcases p with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inr ⟨v,u⟩
    exact Or.inl ⟨v,u⟩
  loopless := by
    constructor
    intro x h
    rcases h with ⟨s,t⟩|⟨s,t⟩ <;> contradiction

theorem construct (V : Type) [Fintype V] : ∃ G : SimpleGraph V, Balanced G := by
  obtain ⟨A,_,c⟩ := exists_subset_card_eq
    (show Fintype.card V / 2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  exact ⟨across A,A,c,fun _ _ => Iff.rfl⟩

end
end Triple
