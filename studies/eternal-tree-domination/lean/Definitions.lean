import Answer

namespace Guards

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

def Adjacent (G : SimpleGraph V) (k : ℕ) (p q : Post V n) :=
  ∃ f : Equiv.Perm (Fin n), ∀ i, G.dist (p i) (q (f i)) ≤ k

def Responses (G : SimpleGraph V) (k : ℕ) {n : ℕ} (p : Post V n) : List V → Prop
  | [] => True
  | v::l => ∃ q, Adjacent G k p q ∧ (∃ i, q i=v) ∧ Responses G k q l

theorem reorder {p : Post V n} {l : List V} (h : Responses G k p l)
    (f : Equiv.Perm (Fin n)) : Served G k (p ∘ f) l := by
  induction l generalizing p f with
  | nil => exact trivial
  | cons v l ih =>
    obtain ⟨q,⟨g,b⟩,⟨i,rfl⟩,t⟩ := h
    refine ⟨q ∘ f.trans g,fun j => b (f j),?_,ih t (f.trans g)⟩
    exact ⟨(f.trans g).symm i,by simp⟩

theorem responses_iff {p : Post V n} (l : List V) :
    Responses G k p l ↔ Served G k p l := by
  refine ⟨fun h => reorder h (Equiv.refl _),?_⟩
  intro h
  induction l generalizing p with
  | nil => exact trivial
  | cons v l ih =>
    obtain ⟨q,b,a,c⟩ := h
    exact ⟨q,⟨Equiv.refl _,b⟩,a,ih c⟩

theorem source_iff : Schedule G k n ↔ ∃ p : Post V n, ∀ l, Responses G k p l := by
  simp only [Schedule,responses_iff]

def Family (G : SimpleGraph V) (k n : ℕ) :=
  ∃ S : Post V n → Prop, (∃ p, S p) ∧
    ∀ p, S p → Covers G k p ∧ ∀ v, ∃ q, S q ∧ Adjacent G k p q ∧ ∃ i, q i=v

theorem strategy_iff : Strategy G k n ↔ Family G k n := by
  constructor
  · rintro ⟨S,a,h⟩
    refine ⟨S,a,fun p b => ⟨live_covers h b,?_⟩⟩
    intro v
    obtain ⟨q,d,e,f⟩ := h p b v
    exact ⟨q,d,⟨Equiv.refl _,e⟩,f⟩
  · rintro ⟨S,⟨u,t⟩,h⟩
    let T (p : Post V n) := ∃ q, S q ∧ ∃ f : Equiv.Perm (Fin n), p=q ∘ f
    refine ⟨T,⟨u,u,t,Equiv.refl _,rfl⟩,?_⟩
    rintro p ⟨q,a,f,rfl⟩ v
    obtain ⟨r,d,⟨g,b⟩,i,rfl⟩ := (h q a).2 v
    exact ⟨r ∘ f.trans g,⟨r,d,f.trans g,rfl⟩,fun j => b (f j),(f.trans g).symm i,by simp⟩

variable [Fintype V]

def BallCover (G : SimpleGraph V) (k : ℕ) (S : Finset V) :=
  ∀ v, ∃ u ∈ S, G.dist u v ≤ k

theorem set_bound {S : Finset V} (h : BallCover G k S) : gamma G k ≤ S.card := by
  let e := Fintype.equivFin ↥S
  have t : Static G k (Fintype.card ↥S) := by
    refine ⟨fun i => (e.symm i).val,fun v => ?_⟩
    obtain ⟨u,a,d⟩ := h v
    exact ⟨e ⟨u,a⟩,by simpa using d⟩
  simpa using gamma_le t

theorem minimum_set (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Finset V, BallCover G k S ∧ S.card=gamma G k := by
  obtain ⟨p,b⟩ := gamma_spec G k
  let S := Finset.univ.image p
  have a : BallCover G k S := by
    intro v
    obtain ⟨i,d⟩ := b v
    exact ⟨p i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,d⟩
  exact ⟨S,a,le_antisymm (by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=p))) (set_bound a)⟩

end Guards
