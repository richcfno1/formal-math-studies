import Spanning

namespace Roman

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem positiveAt (h : G.Connected) {f : V → ℕ} (p : OIDR G f) :
    ∃ u, 2 ≤ f u := by
  obtain ⟨x⟩ := h.nonempty
  by_cases z : f x=0
  · rcases p.2.1 x z with ⟨v,_,a⟩|⟨u,_,_,_,_,a,_⟩
    · exact ⟨v,by omega⟩
    exact ⟨u,by omega⟩
  by_cases e : f x=1
  · obtain ⟨v,_,a⟩ := p.2.2.1 x e
    exact ⟨v,by omega⟩
  exact ⟨x,by omega⟩

theorem firstBound (h : G.Connected) : 2 ≤ gamma G := by
  obtain ⟨f,p,r⟩ := attained G
  obtain ⟨x,t⟩ := positiveAt h p
  rw [←r]
  exact t.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

theorem secondBound (h : G.Connected) (n : 2 ≤ Fintype.card V) : 3 ≤ gamma G := by
  obtain ⟨f,p,r⟩ := attained G
  rw [←r]
  by_cases b : ∃ x, f x=3
  · obtain ⟨x,l⟩ := b
    exact l.ge.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  have a (u v : V) (t : u ≠ v) : f u+f v ≤ ∑ i, f i := by
    rw [← Finset.sum_pair t]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨x,c⟩ := positiveAt h p
  obtain ⟨y,t⟩ := Fintype.exists_ne_of_one_lt_card n x
  by_cases z : f y=0
  · rcases p.2.1 y z with ⟨v,_,e⟩|⟨u,v,l,_,_,d,e⟩
    · exact (b ⟨v,e⟩).elim
    exact le_trans (by omega) (a u v l)
  exact le_trans (by omega) (a y x t)

theorem classification (h : G.Connected) : Bound G ↔ 3 ≤ Fintype.card V := by
  refine ⟨?_,allCycles h⟩
  intro w
  by_contra n
  rw [Bound,tiny (by omega),Finset.card_empty] at w
  by_cases r : 2 ≤ Fintype.card V
  · have := secondBound h r
    omega
  have := firstBound h
  omega

theorem cactusResult (h : G.Connected) (_p : Cactus G) : Bound G ↔ 3 ≤ Fintype.card V :=
  classification h

theorem literal : ¬ Conjecture := by
  intro p
  have v := (cactusResult (connected_top (V:=Fin 2)) (tinyCactus (by simp))).mp
    (p _ _ connected_top (tinyCactus (by simp)))
  simp at v

end Roman
