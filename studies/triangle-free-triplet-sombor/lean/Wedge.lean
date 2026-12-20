import Connected

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {U : Finset V}

theorem off (q : U ⊆ G.neighborFinset x) : x ∉ U := by
  intro h
  exact (mem_neighborFinset _ _ _ |>.mp (q h)).ne rfl

theorem join (h : (⟨x,U⟩ : Σ _ : V, Finset V) ∈ centers G) :
    insert x U ∈ triples G := by
  obtain ⟨q,r⟩ := onCenter.mp h
  refine onThree.mpr ⟨by rw [card_insert_of_notMem (off q),r],
    fromHub _ x (mem_insert_self _ _) ?_⟩
  intro y hy p
  exact (mem_neighborFinset _ _ _).mp (q ((mem_insert.mp hy).resolve_left p))

theorem obtainPair {S : Finset V} (a : S ∈ triples G) :
    ∃ p, ∃ _a : p ∈ centers G, forget p = S := by
  obtain ⟨q,r⟩ := onThree.mp a
  obtain ⟨x,h,t⟩ := hub q r
  refine ⟨⟨x,S.erase x⟩,onCenter.mpr ⟨?_,?_⟩,insert_erase h⟩
  · intro y hy
    exact (mem_neighborFinset _ _ _).mpr (t y (mem_of_mem_erase hy) (mem_erase.mp hy).1)
  rw [card_erase_of_mem h,q]

theorem unique (f : NoTriangle G) {p q : Σ _ : V, Finset V}
    (a : p ∈ centers G) (b : q ∈ centers G) (j : forget p=forget q) : p=q := by
  obtain ⟨x,U⟩ := p
  obtain ⟨y,W⟩ := q
  obtain ⟨u,v⟩ := onCenter.mp a
  obtain ⟨w,_⟩ := onCenter.mp b
  change insert x U = insert y W at j
  by_cases t : x=y
  · subst y
    have l := congrArg (fun S : Finset V => S.erase x) j
    simp only [erase_insert (off u),erase_insert (off w)] at l
    rw [l]
  have h : y ∈ U :=
    (mem_insert.mp (show y ∈ insert x U by rw [j]; exact mem_insert_self _ _)).resolve_left (Ne.symm t)
  obtain ⟨z,hz,p⟩ := exists_mem_ne (show 1 < U.card by omega) y
  have s : z ∈ W :=
    (mem_insert.mp (show z ∈ insert y W by rw [←j]; exact mem_insert_of_mem hz)).resolve_left p
  exact (f x y z ((mem_neighborFinset _ _ _).mp (u h))
    ((mem_neighborFinset _ _ _).mp (w s)) ((mem_neighborFinset _ _ _).mp (u hz)).symm).elim

theorem wedges (f : NoTriangle G) :
    TSO G = ∑ x, ∑ U ∈ pairs G x, mass G (insert x U) := by
  have e : (∑ p ∈ centers G, mass G (forget p)) = TSO G :=
    sum_bij (fun p _ => forget p) (fun _ a => join a)
      (fun _ a _ b j => unique f a b j) (fun _ h => obtainPair h) (fun _ _ => rfl)
  rw [← e,centers,sum_sigma]
  rfl

end
end Triple
