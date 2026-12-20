import Game

namespace Lights

open SimpleGraph
open scoped Classical

variable {V : Type} {l : ℕ} [Fintype V]

noncomputable def edges (G : SimpleGraph V) := G.edgeFinset.card

theorem sum_degree (G : SimpleGraph V) : ∑ v, G.degree v=2*edges G :=
  G.sum_degrees_eq_twice_card_edges

theorem complement (G : SimpleGraph V) :
    2*(edges Gᶜ+edges G)=Fintype.card V*(Fintype.card V-1) := by
  rw [Nat.mul_add,← sum_degree,← sum_degree,← Finset.sum_add_distrib]
  have e (v : V) : Gᶜ.degree v+G.degree v=Fintype.card V-1 := by
    have t := degree_lt_card_verts (G:=G) v
    rw [degree_compl]
    omega
  refine (Finset.sum_const_nat (m:=Fintype.card V-1) ?_).trans (by simp)
  intro v _
  convert e v using 3

theorem complement_edges (G : SimpleGraph V) :
    edges Gᶜ+edges G=(Fintype.card V).choose 2 := by
  rw [Nat.choose_two_right,← complement G]
  omega

theorem bounded (G : SimpleGraph V) : edges G ≤ (Fintype.card V).choose 2 := by
  have := complement_edges G
  omega

noncomputable def around (G : SimpleGraph V) (x : State V l) (v : V) :=
  ∑ u ∈ G.neighborFinset v,x u

theorem row (G : SimpleGraph V) (x : State V l) (v : V) :
    change Gᶜ x v + around G x v = ∑ u, x u := by
  have h : G.neighborFinset v=Finset.univ.filter (G.Adj v) := by
    ext w
    simp
  unfold around change
  rw [h,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases e : G.Adj v u
  · simp [compl_adj,e,e.ne]
  · have a : v=u ∨ Gᶜ.Adj v u := by rw [compl_adj]; tauto
    rw [ite_eq_left a,ite_eq_right e,add_zero]

theorem constant {G : SimpleGraph V} {x : State V l} {c : ZMod l}
    (a : change Gᶜ x=fun _ => c) (v : V) :
    around G x v=(∑ u, x u)-c := by
  have t := row G x v
  rw [a] at t
  exact eq_sub_of_add_eq' t

theorem transfers [NeZero l] {G : SimpleGraph V} (w : Winnable Gᶜ l) :
    ∃ x : State V l, ∀ v, around G x v=(∑ u, x u)-1 := by
  obtain ⟨x,e⟩ := winnable_iff.mp w (fun _ => 1)
  exact ⟨x,constant e⟩

end Lights
