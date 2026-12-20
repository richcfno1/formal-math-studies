import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace Avoid
variable {V E : Type}

def Same (x y : V × V) : Prop := x = y ∨ x = y.swap

theorem ordered (a b c d : V) :
    Same (a,b) (c,d) ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by simp [Same]

theorem same_link {x y z : V × V} (a : Same x y) (b : Same x z) : Same y z := by
  unfold Same at *
  rcases a with rfl|rfl <;> rcases b with b|b <;> grind

/-- Finite undirected graph represented by one oriented pair per edge. -/
structure Graph (V E : Type) where
  edge : E → V × V
  distinct : ∀ e, (edge e).1 ≠ (edge e).2
  simple : ∀ e d, Same (edge e) (edge d) → e = d
  incident : ∀ v, ∃ e, v = (edge e).1 ∨ v = (edge e).2

def Graph.Adj (G : Graph V E) (a b : V) : Prop := ∃ e, Same (a,b) (G.edge e)

def Graph.Bipartite (G : Graph V E) : Prop :=
  ∃ color : V → Bool, ∀ a b, G.Adj a b → color a ≠ color b

variable {G : Graph V E} {m : ℕ} {r : V} {f g : ℕ → V}

theorem turn {x y : V} (p : G.Adj x y) : G.Adj y x := by
  obtain ⟨e,h⟩ := p
  exact ⟨e,same_link (Or.inr rfl) h⟩

theorem separate {x y : V} (p : G.Adj x y) : x ≠ y := by
  obtain ⟨e,h⟩ := p
  have d := G.distinct e
  rw [← (show ((G.edge e).1,(G.edge e).2) = G.edge e from rfl),ordered] at h
  grind

def Uses (G : Graph V E) (f : ℕ → V) (e : E) (t : ℕ) : Prop :=
  Same (f t,f (t+1)) (G.edge e)

structure Circuit (G : Graph V E) (m : ℕ) (r : V) (f : ℕ → V) : Prop where
  first : f 0 = r
  last : f m = r
  step : ∀ t < m, G.Adj (f t) (f (t+1))
  once : ∀ e, ∃! t, t < m ∧ Uses G f e t

def Apart (G : Graph V E) (m : ℕ) (f g : ℕ → V) : Prop :=
  ∀ t, 0 < t → t < m → f t ≠ g t ∧ ¬ G.Adj (f t) (g t)

def Doubly (G : Graph V E) (m : ℕ) : Prop :=
  ∀ v, ∃ f g, Circuit G m v f ∧ Circuit G m v g ∧ Apart G m f g

/-- Covering every edge in exactly |E| steps suffices for an Euler circuit. -/
theorem build [Fintype E] (hm : Fintype.card E = m) (a : f 0 = r) (b : f m = r)
    (h : ∀ e, ∃ t < m, Uses G f e t) : Circuit G m r f := by
  have hh : ∀ e, ∃ t : Fin m, Uses G f e t.val := by
    intro e
    obtain ⟨t,ht,he⟩ := h e
    exact ⟨⟨t,ht⟩,he⟩
  choose t ht using hh
  have inj : Function.Injective t := by
    intro i j eq
    have hi := ht i
    rw [eq] at hi
    exact G.simple _ _ (same_link hi (ht j))
  have sur := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨inj, by rw [Fintype.card_fin,hm]⟩).2
  have pull : ∀ i < m, ∃ e, (t e).val = i := by
    intro i hi
    obtain ⟨e,he⟩ := sur ⟨i,hi⟩
    exact ⟨e,congrArg Fin.val he⟩
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    obtain ⟨e,rfl⟩ := pull i hi
    exact ⟨e,ht e⟩
  · intro e
    refine ⟨(t e).val,⟨(t e).isLt,ht e⟩,?_⟩
    rintro i ⟨hi,u⟩
    obtain ⟨k,rfl⟩ := pull i hi
    rw [G.simple k e (same_link (ht k) u)]

theorem Circuit.visits (h : Circuit G m r f) (v : V) :
    ∃ t < m, f t = v := by
  obtain ⟨e,hv⟩ := G.incident v
  obtain ⟨t,⟨ht,he⟩,_⟩ := h.once e
  have p : f t = v ∨ f (t+1) = v := by
    unfold Uses at he
    rw [← (show ((G.edge e).1,(G.edge e).2) = G.edge e from rfl),ordered] at he
    grind
  rcases p with p|p
  · exact ⟨t,ht,p⟩
  · by_cases d : t+1 < m
    · exact ⟨t+1,d,p⟩
    rw [show t+1=m by omega,h.last] at p
    exact ⟨0,by omega,h.first.trans p⟩

theorem Circuit.no_return (h : Circuit G m r f) {i : ℕ} (hi : i+1 < m) :
    f i ≠ f (i+2) := by
  intro e
  obtain ⟨k,hk⟩ := h.step i (by omega)
  have e1 : Uses G f k (i+1) := by
    unfold Uses
    rw [← e]
    exact same_link (Or.inr rfl) hk
  have ne := (h.once k).unique (y₁ := i) ⟨by omega,hk⟩ ⟨hi,e1⟩
  omega

theorem Circuit.exits (h : Circuit G m r f) {x y : V} (ha : G.Adj x y) :
    ∃ t < m, (f t = x ∧ f (t+1) = y) ∨ (f t = y ∧ f (t+1) = x) := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨t,⟨ht,hu⟩,_⟩ := h.once e
  refine ⟨t,ht,(ordered _ _ _ _).mp ?_⟩
  unfold Uses at hu
  unfold Same at hu he ⊢
  rcases hu with hu|hu <;> rcases he with he|he <;> grind

end Avoid
