import Groups

namespace Roman

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

structure Plan (G : SimpleGraph V) extends Parts G where
  color : V → Fin 2
  removed : Finset V
  prop : ∀ x y, G.Adj x y → x ∉ removed → y ∉ removed → color x ≠ color y

namespace Plan

variable (P : Plan G) (i : Fin 2) {x y : V}

def chosen (i : Fin 2) (x : V) := P.color x=i ∧ x ∉ P.removed ∧ P.k x ≤ 2

noncomputable def label (i : Fin 2) (x : V) : ℕ :=
  if G.degree x=1 then
    if P.chosen i (P.home x) then 2 else 0
  else if P.chosen i x then 0 else if P.k x=1 then 2 else 3

theorem range (x : V) : P.label i x ≤ 3 ∧ P.label i x ≠ 1 := by
  unfold label
  split_ifs <;> decide

theorem high (a : G.Adj x y) (z : G.degree x ≠ 1) (p : P.label i x=0) : 2 ≤ P.label i y := by
  have c : P.chosen i x := by
    unfold label at p
    split_ifs at p <;> first | contradiction | assumption
  by_cases d : G.degree y=1
  · have t := P.leaf y d
    obtain ⟨v,m⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree y).trans d)
    have b := a.symm
    rw [← mem_neighborFinset,m,Finset.mem_singleton] at t b
    simp [label,d,t.trans b.symm,c]
  have u : ¬P.chosen i y := by
    intro q
    exact P.prop x y a c.2.1 q.2.1 (c.1.trans q.1.symm)
  unfold label
  split_ifs <;> decide

theorem support (h : G.degree x=1) (e : P.label i x=0) : P.label i (P.home x)=3 := by
  have o := P.heavy x
  have l := P.more h
  have t : ¬P.chosen i (P.home x) := by
    intro q
    simp [label,h,q] at e
  simp [label,t,show G.degree (P.home x) ≠ 1 by omega,show P.k (P.home x) ≠ 1 by omega]

theorem separated (a : G.Adj x y) (p : P.label i x=0) : P.label i y ≠ 0 := by
  by_cases d : G.degree x=1
  · have t := P.leaf x d
    obtain ⟨v,m⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree x).trans d)
    rw [← mem_neighborFinset,m,Finset.mem_singleton] at t a
    rw [a.trans t.symm,P.support i d p]
    decide
  have := P.high i a d p
  omega

theorem valid : OIDR G (P.label i) := by
  refine ⟨fun x => (P.range i x).1,?_,fun v a => ((P.range i v).2 a).elim,
    fun _ _ a => P.separated i a⟩
  intro x e
  by_cases d : G.degree x=1
  · exact Or.inl ⟨P.home x,P.leaf x d,P.support i d e⟩
  have l : 1 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]
    have := posDegree P.conn (P.size.trans' (by decide)) x
    omega
  obtain ⟨u,a,v,b,n⟩ := Finset.one_lt_card.mp l
  rw [mem_neighborFinset] at a b
  by_cases g : P.label i u=3
  · exact Or.inl ⟨u,a,g⟩
  by_cases h : P.label i v=3
  · exact Or.inl ⟨v,b,h⟩
  have := P.high i a d e
  have := P.high i b d e
  have := (P.range i u).1
  have := (P.range i v).1
  exact Or.inr ⟨u,v,n,a,b,by omega,by omega⟩

end Plan
end Roman
