import Exact
import Mathlib.Algebra.BigOperators.Fin

namespace Roman.Family

open SimpleGraph
open scoped Classical

abbrev Id (k : ℕ) := Fin (k+1)
abbrev V (k : ℕ) := Id k × Fin 3 × Bool
abbrev tag : Fin 3 × Bool := (0,false)

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj x y := x ≠ y ∧
    ((x.1=y.1 ∧ ((x.2.2=false ∧ y.2.2=false) ∨ x.2.1=y.2.1)) ∨
      (x.2=tag ∧ y.2=tag ∧ (x.1=0 ∨ y.1=0)))
  symm := ⟨by intro x y a; tauto⟩
  loopless := ⟨by simp⟩

variable {k : ℕ} {i j : Id k} {a b : Fin 3}

abbrev core (i : Id k) (a : Fin 3) : V k := (i,a,false)
abbrev tip (i : Id k) (a : Fin 3) : V k := (i,a,true)
abbrev root (i : Id k) : V k := (i,tag)

theorem pair (i : Id k) (a : Fin 3) : (graph k).Adj (core i a) (tip i a) :=
  ⟨by simp [core,tip],Or.inl ⟨rfl,Or.inr rfl⟩⟩

theorem side (i : Id k) (d : a ≠ b) : (graph k).Adj (core i a) (core i b) :=
  ⟨by simp [core,d],Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem hub (d : i ≠ 0) : (graph k).Adj (root 0) (root i) :=
  ⟨by simp [root,d.symm],Or.inr ⟨rfl,rfl,Or.inl rfl⟩⟩

theorem leaf {y : V k} (h : (graph k).Adj (tip i a) y) : y=core i a := by
  rcases y with ⟨j,b,t⟩
  cases t <;> simp [graph,tip,core,tag] at h ⊢ <;> grind

theorem connected (k : ℕ) : (graph k).Connected := by
  refine ((graph k).connected_iff_exists_forall_reachable).mpr ⟨root 0,?_⟩
  rintro ⟨i,a,b⟩
  have h : (graph k).Reachable (root 0) (root i) := by
    by_cases e : i=0
    · rw [e]
    exact (hub e).reachable
  have g : (graph k).Reachable (root 0) (core i a) := by
    by_cases e : a=0
    · rw [e]; exact h
    exact h.trans (side i (Ne.symm e)).reachable
  cases b
  · exact g
  exact g.trans (pair i a).reachable

theorem order (k : ℕ) : Fintype.card (V k)=6*(k+1) := by
  simp [V,Id]
  omega

end Roman.Family
