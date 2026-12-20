import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace Roman

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

def OIDR (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v=0 →
    (∃ w, G.Adj v w ∧ f w=3) ∨
      ∃ u w, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧ f u=2 ∧ f w=2) ∧
  (∀ v, f v=1 → ∃ w, G.Adj v w ∧ (f w=2 ∨ f w=3)) ∧
  (∀ v w, G.Adj v w → f v=0 → f w ≠ 0)

theorem possible (G : SimpleGraph V) : ∃ n : ℕ, ∃ f, OIDR G f ∧ ∑ v, f v=n :=
  ⟨_,fun _ => 2,by simp [OIDR],rfl⟩

noncomputable def gamma (G : SimpleGraph V) := Nat.find (possible G)

theorem attained (G : SimpleGraph V) : ∃ f, OIDR G f ∧ ∑ v, f v=gamma G :=
  Nat.find_spec (possible G)

theorem upper {f : V → ℕ} (p : OIDR G f) : gamma G ≤ ∑ v, f v :=
  Nat.find_min' (possible G) ⟨f,p,rfl⟩

noncomputable def cycles (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.filter (fun C => ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset=C)

def Cactus (G : SimpleGraph V) :=
  ∀ C ∈ cycles G, ∀ D ∈ cycles G, ∀ e ∈ C, e ∈ D → C=D

def Bound (G : SimpleGraph V) := 4*gamma G ≤ 5*Fintype.card V+2*(cycles G).card

def Conjecture := ∀ (U : Type) [Fintype U] (H : SimpleGraph U), H.Connected → Cactus H → Bound H

theorem cycleMem {C : Finset (Sym2 V)} :
    C ∈ cycles G ↔ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.edges.toFinset=C :=
  by simp [cycles]

theorem tiny (n : Fintype.card V < 3) : cycles G=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C q
  obtain ⟨v,p,h,_⟩ := cycleMem.mp q
  exact n.not_ge (h.three_le_length.trans
    (h.length_le_natCard.trans_eq Nat.card_eq_fintype_card))

theorem tinyCactus (n : Fintype.card V < 3) : Cactus G := by simp [Cactus,tiny n]

theorem posDegree (c : G.Connected) (n : 2 ≤ Fintype.card V) (x : V) : 0 < G.degree x := by
  obtain ⟨y,_,z,_,e⟩ := Finset.one_lt_card.mp (Finset.card_univ.trans_ge n)
  have : ∃ w, x≠w := by
    by_cases t : x=y
    · exact ⟨z,t ▸ e⟩
    exact ⟨y,t⟩
  obtain ⟨w,g⟩ := this
  obtain ⟨p,_⟩ := c.exists_walk_length_eq_dist x w
  cases p with
  | nil => exact (g rfl).elim
  | cons a _ => exact a.degree_pos_left

omit [Fintype V] in
theorem reaches {S : Set V} (c : G.Connected) (m : x ∈ S)
    (p : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (z : V) : z ∈ S := by
  obtain ⟨w⟩ := c.preconnected x z
  induction w with
  | nil => exact m
  | cons a _ ih => exact ih (p _ m _ a)

theorem leafAdj (c : G.Connected) (n : 3 ≤ Fintype.card V) (a : G.Adj x y)
    (h : G.degree x=1) : 2 ≤ G.degree y := by
  have o {u v : V} (d : G.degree u=1) (l : G.Adj u v) (w : V) (t : G.Adj u w) : w=v := by
    obtain ⟨z,g⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans d)
    rw [← mem_neighborFinset,g,Finset.mem_singleton] at l t
    exact t.trans l.symm
  by_contra q
  have b : G.degree y=1 := by have := a.degree_pos_right; omega
  have all (z : V) : z ∈ ({x,y} : Set V) := by
    refine reaches c (Set.mem_insert x _) ?_ z
    rintro u (rfl|rfl) v t
    · simp [o h a v t]
    simp [o b a.symm v t]
  have sub : Finset.univ ⊆ ({x,y} : Finset V) := by
    intro z _
    simpa using all z
  have l := Finset.card_le_card sub
  rw [Finset.card_univ,Finset.card_pair a.ne] at l
  omega

end Roman
