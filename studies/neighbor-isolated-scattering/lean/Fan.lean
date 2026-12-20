import Gain

namespace Scatter
namespace Wheels

open Finset
open scoped Classical

abbrev Pos := Fin 6

abbrev close (x y : Pos) : Prop :=
  x=y ∨ (x.val+1)%6=y.val ∨ (y.val+1)%6=x.val

theorem flip : ∀ a b, close a b → close b a := by decide

/-- One deleted closed neighborhood leaves an induced path of order three. -/
theorem local_path : ∀ d : Pos, ∃ x y z : Pos, ¬close d x ∧ ¬close d y ∧
    ¬close d z ∧ close x y ∧ close y z ∧ ¬close x z := by decide

/-- Two different deleted neighborhoods leave a clique or nothing. -/
theorem local_clique : ∀ d e x y : Pos, d ≠ e → ¬close d x → ¬close d y →
    ¬close e x → ¬close e y → close x y := by decide

theorem target : ∀ x : Pos, ¬close 0 x ∧ ¬close 2 x ↔ x=4 := by decide

abbrev Vertex (b m : ℕ) := Fin (b+1) ⊕ Fin m × Pos

variable {b m : ℕ}

def touch : Vertex b m → Vertex b m → Prop
  | .inr (i,x), .inr (j,y) => i=j ∧ close x y
  | _, _ => True

def fan (b m : ℕ) : Graph (Vertex b m) where
  near := touch
  refl x := by
    rcases x with _|⟨i,v⟩
    · trivial
    · exact ⟨rfl,Or.inl rfl⟩
  symm := by
    rintro (x|⟨i,u⟩) (y|⟨j,v⟩) h
    · trivial
    · trivial
    · trivial
    · exact ⟨h.1.symm,flip _ _ h.2⟩

def hub (v : Fin (b+1)) : Vertex b m := .inl v
def site (i : Fin m) (x : Pos) : Vertex b m := .inr (i,x)

theorem universal (a : Fin (b+1)) (x : Vertex b m) : (fan b m).near (hub a) x := by
  cases x <;> trivial

theorem same (i j : Fin m) (x y : Pos) :
    (fan b m).near (site i x) (site j y) ↔ i=j ∧ close x y := Iff.rfl

theorem connected (b m : ℕ) : (fan b m).Connected univ := by
  intro x hx y hy
  exact .step (.edge hx (mem_univ _) ((fan b m).symm (universal 0 x))) (universal 0 y) hy

theorem incomplete (b : ℕ) (hm : 0 < m) : ¬(fan b m).Clique univ := by
  let i : Fin m := ⟨0,hm⟩
  intro e
  have a := e (site i 0) (mem_univ _) (site i 3) (mem_univ _)
  exact (by decide : ¬close 0 3) ((same _ _ _ _).mp a).2

theorem size (b m : ℕ) : Fintype.card (Vertex b m) = b+1+6*m := by
  simp [Vertex,Pos,mul_comm]

theorem no_hub {S : Finset (Vertex b m)} (h : ((fan b m).survive S).Nonempty) :
    ∀ a, hub a ∉ S := by
  obtain ⟨x,mx⟩ := h
  exact fun a ma => ((fan b m).survives _ _).mp mx _ ma (universal a _)

theorem hub_destroyed {S : Finset (Vertex b m)} (h : S.Nonempty) :
    ∀ a, hub a ∉ (fan b m).survive S := by
  obtain ⟨x,mx⟩ := h
  exact fun a ma => ((fan b m).survives _ _).mp ma _ mx ((fan b m).symm (universal a _))

def slot (d : Fin m) : Vertex b m → Fin m
  | .inl _ => d
  | .inr (i,_) => i

theorem branch {S : Finset (Vertex b m)} (h : S.Nonempty) (d : Fin m)
    {x y : Vertex b m} (path : (fan b m).Reach ((fan b m).survive S) x y) :
    slot d x=slot d y := by
  induction path with
  | stay => rfl
  | @step v w p n mw ih =>
    refine ih.trans ?_
    rcases v with a|⟨i,u⟩
    · exact (hub_destroyed h a p.ends.2).elim
    rcases w with a|⟨j,v⟩
    · exact (hub_destroyed h a mw).elim
    exact ((same _ _ _ _).mp n).1

end Wheels
end Scatter
