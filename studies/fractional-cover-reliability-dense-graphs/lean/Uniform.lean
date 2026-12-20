import Dense
import Mathlib.Logic.Equiv.Fintype

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

omit [Fintype V] in
theorem send (a b : Finset V) (h : a.card=b.card) {x y : V} (u : x ∉ a) (v : y ∉ b) :
    ∃ σ : Equiv.Perm V, σ x=y ∧ ∀ t, t ∈ a ↔ σ t ∈ b := by
  obtain ⟨f,q⟩ := Equiv.Perm.exists_map_finset_eq a b h
  have m (t : V) : t ∈ a ↔ f t ∈ b := by rw [← q]; simp
  refine ⟨f.trans (Equiv.swap (f x) y),by simp,fun t => ?_⟩
  have l : f x ∉ b := mt (m x).mpr u
  rw [m,Equiv.trans_apply]
  by_cases e : f t=f x
  · simp [e,l,v]
  by_cases d : f t=y
  · simp [d,l,v]
  rw [Equiv.swap_apply_of_ne_of_ne e d]

omit [Fintype V] in
theorem centredAdj {x : V} (z : Center G x) (a b : V) :
    Gᶜ.Adj a b ↔ (a=x ∧ Gᶜ.Adj x b) ∨ (b=x ∧ Gᶜ.Adj x a) := by
  constructor
  · intro t
    rcases z a b t with rfl|rfl
    · exact Or.inl ⟨rfl,t⟩
    exact Or.inr ⟨rfl,t.symm⟩
  rintro (⟨rfl,t⟩|⟨rfl,t⟩)
  · exact t
  exact t.symm

theorem sameShape {x y : V} (u : Center G x) (v : Center H y)
    (d : G.edgeFinset.card=H.edgeFinset.card) : Nonempty (G ≃g H) := by
  have h : (Gᶜ.neighborFinset x).card = (Hᶜ.neighborFinset y).card := by
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
      (centerIff x).mp u,(centerIff y).mp v]
    have := complement G
    have := complement H
    omega
  obtain ⟨f,fx,p⟩ := send _ _ h (x:=x) (y:=y) (by simp) (by simp)
  simp only [mem_neighborFinset] at p
  have w (a b : V) : Gᶜ.Adj a b ↔ Hᶜ.Adj (f a) (f b) := by
    rw [centredAdj u,centredAdj v,p,p,← fx]
    simp
  refine ⟨⟨f,?_⟩⟩
  intro a b
  change H.Adj (f a) (f b) ↔ G.Adj a b
  by_cases eq : a=b
  · simp [eq]
  have q := w a b
  apply not_iff_not.mp
  simpa [compl_adj,eq] using q.symm

theorem sameProb (i : G ≃g H) (p q : ℝ) : prob G p q = prob H p q := by
  let e := i.toEquiv
  let f : Label V ≃ Label V := Equiv.arrowCongr e (Equiv.refl _)
  have h (c : Label V) (x : V) : f c (i x) = c x := by
    change c (e.symm (e x))=c x
    simp
  unfold prob
  apply Finset.sum_equiv f
  · intro c
    simp only [valid,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro a x y z
      obtain ⟨x,rfl⟩ := i.surjective x
      obtain ⟨y,rfl⟩ := i.surjective y
      rw [h,h]
      exact a _ _ (i.map_rel_iff.mp z)
    intro b x y z
    simpa only [h] using b _ _ (i.map_rel_iff.mpr z)
  intro c _
  have k (j : Fin 3) : mult c j = mult (f c) j := by
    unfold mult
    exact Finset.card_equiv e fun x => by
      change _ ↔ i x ∈ _
      simp [h]
  simp only [weight,k]

theorem bestFirst {m t : ℕ} {e : ℝ} (l : 3 ≤ t) (u : t+2 ≤ Fintype.card V)
    (s : m = size (Fintype.card V) t) (p : Small (Fintype.card V) e) (g : Class G m) :
    Test G m e (1/2) ↔ ∃ x, Center G x := by
  subst m
  constructor
  · intro j
    obtain ⟨H,y,b,w⟩ := (centers l u).1
    by_contra! a
    exact (winsAtFirst (g.2.trans b.2.symm) w a p).not_ge (j H b)
  rintro ⟨x,f⟩ H b
  by_cases q : ∃ y, Center H y
  · obtain ⟨y,d⟩ := q
    obtain ⟨i⟩ := sameShape d f (b.2.trans g.2.symm)
    exact (sameProb i _ _).le
  push Not at q
  exact (winsAtFirst (b.2.trans g.2.symm) f q p).le

end
end FRel
