import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

/-! Finite simple graphs store one representative per unordered edge.
The objective counts vertex sets, not embeddings or orientations. -/
namespace OddPaths
open Finset Filter Topology
open scoped Classical
noncomputable section

structure Graph (V : Type) where
  edges : Finset (V × V)
  unique : ∀ x y, (x,y) ∈ edges → (y,x) ∉ edges

def near {k : ℕ} (i j : Fin k) := i.val+1 = j.val ∨ j.val+1 = i.val

variable {V W : Type} {m k : ℕ}

namespace Graph

def adj (G : Graph V) (x y : V) := (x,y) ∈ G.edges ∨ (y,x) ∈ G.edges
def size (G : Graph V) := G.edges.card

theorem symm (G : Graph V) (x y : V) : G.adj x y ↔ G.adj y x := or_comm

theorem loop (G : Graph V) (x : V) : ¬ G.adj x x := by
  rintro (e|e) <;> exact G.unique _ _ e e

variable [Fintype V] [DecidableEq V]

def fromRelation (R : V → V → Prop) : Graph V where
  edges := univ.filter (fun e => R e.1 e.2 ∧ Fintype.equivFin V e.1 < Fintype.equivFin V e.2)
  unique := by
    intro x y e v
    exact lt_asymm (mem_filter.mp e).2.2 (mem_filter.mp v).2.2

omit [DecidableEq V] in
theorem represents (R : V → V → Prop) (s : ∀ x y, R x y → R y x)
    (l : ∀ x, ¬R x x) (x y : V) : (fromRelation R).adj x y ↔ R x y := by
  simp only [adj,fromRelation,mem_filter,mem_univ,true_and]
  rcases lt_trichotomy (Fintype.equivFin V x) (Fintype.equivFin V y) with p|p|p
  · simp [p,not_lt.mpr p.le]
  · have := (Fintype.equivFin V).injective p
    subst y; simp [l]
  · simp [p,not_lt.mpr p.le]
    exact ⟨s _ _,s _ _⟩

def isPath (G : Graph V) (k : ℕ) (S : Finset V) :=
  ∃ w : Fin k → V, Function.Injective w ∧ S = univ.image w ∧
    ∀ i j, G.adj (w i) (w j) ↔ near i j

def paths (G : Graph V) (k : ℕ) : Finset (Finset V) := univ.filter (G.isPath k)
def copies (G : Graph V) (k : ℕ) := (G.paths k).card

theorem mem_paths (G : Graph V) (S : Finset V) : S ∈ G.paths k ↔ G.isPath k S := by
  simp [paths]

def ends (G : Graph V) := G.edges.image Prod.fst ∪ G.edges.image Prod.snd

omit [Fintype V] in
theorem live (G : Graph V) {x y : V} (h : G.adj x y) : x ∈ G.ends := by
  apply mem_union.mpr
  rcases h with a|a
  · exact Or.inl (mem_image.mpr ⟨(x,y),a,rfl⟩)
  · exact Or.inr (mem_image.mpr ⟨(y,x),a,rfl⟩)

omit [Fintype V] in
theorem on_ends (G : Graph V) {S : Finset V} (p : G.isPath k S) (h : 2 ≤ k) :
    S ⊆ G.ends := by
  obtain ⟨w,_,rfl,a⟩ := p
  intro x r
  obtain ⟨i,_,rfl⟩ := mem_image.mp r
  by_cases z : i.val=0
  · exact G.live ((a i ⟨1,by omega⟩).mpr (Or.inl (by simp [z])))
  · exact G.live ((a i ⟨i.val-1,by omega⟩).mpr (Or.inr (by simp; omega)))

theorem copies_bound (G : Graph V) (h : 2 ≤ k) : G.copies k ≤ 2^(2*G.size) := by
  have a : G.paths k ⊆ G.ends.powerset :=
    fun S s => mem_powerset.mpr (G.on_ends ((G.mem_paths S).mp s) h)
  have b : G.ends.card ≤ 2*G.size := by
    rw [ends,two_mul]
    exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  exact (card_le_card a).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) b)

def matching (m : ℕ) : Graph (Fin m × Bool) where
  edges := univ.image (fun i : Fin m => ((i,false),(i,true)))
  unique := by
    intro x y e t
    obtain ⟨i,_,eq⟩ := mem_image.mp e
    obtain ⟨j,_,ne⟩ := mem_image.mp t
    simp only [Prod.mk.injEq] at eq ne
    rw [← eq.1] at ne
    simp at ne

theorem matching_size (m : ℕ) : (matching m).size = m := by
  rw [size,matching,card_image_of_injective]
  · simp
  · exact fun _ _ h => congrArg (fun e => e.1.1) h

end Graph

def attainable (k m : ℕ) : Set ℕ :=
  {a | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V),
    G.size = m ∧ G.copies k = a}

def rho (k m : ℕ) := sSup (attainable k m)

theorem bounded (h : 2 ≤ k) (m : ℕ) : BddAbove (attainable k m) := by
  use 2^(2*m)
  rintro a ⟨V,d,e,G,rfl,rfl⟩
  exact G.copies_bound h

theorem attained (h : 2 ≤ k) (m : ℕ) : rho k m ∈ attainable k m := by
  apply Nat.sSup_mem _ (bounded h m)
  exact ⟨_,Fin m × Bool,inferInstance,inferInstance,Graph.matching m,Graph.matching_size m,rfl⟩

theorem below [Fintype V] [DecidableEq V] (G : Graph V) (h : 2 ≤ k) (e : G.size = m) :
    G.copies k ≤ rho k m :=
  le_csSup (bounded h m) ⟨V,inferInstance,inferInstance,G,e,rfl⟩

def claimed (k m : ℕ) : ℝ := 4 * ((m:ℝ)/((k:ℝ)+1)) ^ ((k+1)/2)
def prediction (k : ℕ) :=
  Tendsto (fun m => (rho k m : ℝ) / claimed k m) atTop (𝓝 1)
def Conjecture10 := ∀ k : ℕ, 5 ≤ k → Odd k → prediction k

end
end OddPaths
