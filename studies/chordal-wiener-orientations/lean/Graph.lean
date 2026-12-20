import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Basic

/-! Ordered-pair Wiener index with distance zero for an unreachable pair. -/
namespace Wiener
open Finset
open scoped Classical

abbrev Rel (V : Type) := V → V → Prop
variable {V : Type} {G D : Rel V} {x y z : V} {n m : ℕ}

inductive Walk (D : Rel V) : V → V → ℕ → Prop where
  | refl (u : V) : Walk D u u 0
  | cons {u v w : V} {k : ℕ} : D u v → Walk D v w k → Walk D u w (k+1)

def Reach (D : Rel V) (u v : V) : Prop := ∃ k, Walk D u v k
def Strong (D : Rel V) : Prop := ∀ u v, Reach D u v

noncomputable def dist (D : Rel V) (u v : V) : ℕ :=
  if h : Reach D u v then Nat.find h else 0

noncomputable def W [Fintype V] (D : Rel V) : ℤ :=
  ∑ u : V, ∑ v : V, (dist D u v : ℤ)

structure Orientation (G D : Rel V) : Prop where
  edge : ∀ u v, G u v ↔ D u v ∨ D v u
  asymm : ∀ u v, D u v → ¬ D v u

structure Simple (G : Rel V) : Prop where
  symm : ∀ u v, G u v → G v u
  loopless : ∀ u, ¬ G u u

/-- Deletion of any one vertex leaves all other vertices mutually reachable. -/
def TwoConnected [Fintype V] (G : Rel V) : Prop :=
  3 ≤ Fintype.card V ∧ Strong G ∧
  ∀ a u v, u ≠ a → v ≠ a → Reach (fun x y => x ≠ a ∧ y ≠ a ∧ G x y) u v

/-- Every cycle of length at least four has a chord. Indices use the ordinary
    order on [0,r), with the closing edge between 0 and r−1. -/
def cycleAdjacent (r i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=r) ∨ (j=0 ∧ i+1=r)

def Chordal (G : Rel V) : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ c : Fin r → V, Function.Injective c →
    (∀ i j : Fin r, cycleAdjacent r i.val j.val → G (c i) (c j)) →
    ∃ i j : Fin r, ¬ cycleAdjacent r i.val j.val ∧ G (c i) (c j)

/-- Knor, Škrekovski and Tepeh, Ars Math. Contemp. 24 (2024), Conjecture 4.5. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : Rel V), Simple G → TwoConnected G → Chordal G →
    ∃ D, Orientation G D ∧ Strong D ∧ ∀ E, Orientation G E → W E ≤ W D

abbrev Base (m : ℕ) := Fin m × Bool
abbrev Vertex (m : ℕ) := Option (Base m)

def idx (x : Base m) : ℕ := 2*x.1.val + if x.2 then 1 else 0

def cone (m : ℕ) : Rel (Vertex m)
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some x, some y => x ≠ y ∧ idx x ≤ idx y + 2 ∧ idx y ≤ idx x + 2

theorem Walk.one (e : D x y) : Walk D x y 1 := .cons e (.refl y)
theorem Walk.append (p : Walk D x y n) (q : Walk D y z m) : Walk D x z (n+m) := by
  induction p with
  | refl => simpa using q
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih q)

theorem Walk.reach (p : Walk D x y n) : Reach D x y := ⟨n,p⟩
theorem Reach.trans (p : Reach D x y) (q : Reach D y z) : Reach D x z := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact (a.append b).reach

theorem Reach.shortest (h : Reach D x y) : Walk D x y (dist D x y) := by
  rw [dist,dite_eq_left h]
  exact Nat.find_spec h

theorem Walk.bound (p : Walk D x y n) : dist D x y ≤ n := by
  rw [dist,dite_eq_left p.reach]
  exact Nat.find_min' _ p

theorem dist_self (D : Rel V) (u : V) : dist D u u = 0 :=
  Nat.eq_zero_of_le_zero (Walk.refl u).bound

theorem Strong.tri (s : Strong D) (u v w : V) :
    dist D u w ≤ dist D u v + dist D v w :=
  ((s u v).shortest.append (s v w).shortest).bound

def rev (D : Rel V) : Rel V := fun u v => D v u
@[simp] theorem rev_rev (D : Rel V) : rev (rev D) = D := rfl
theorem Walk.reverse (p : Walk D x y n) : Walk (rev D) y x n := by
  induction p with
  | refl => exact .refl _
  | @cons u v w k e _ ih => exact ih.append (Walk.one (D:=rev D) e)

theorem Strong.reverse (s : Strong D) : Strong (rev D) :=
  fun u v => (s v u).shortest.reverse.reach

theorem Orientation.reverse (o : Orientation G D) : Orientation G (rev D) :=
  ⟨fun u v => (o.edge u v).trans or_comm, fun u v => o.asymm v u⟩

theorem Strong.rev_dist (s : Strong D) (u v : V) : dist (rev D) u v = dist D v u :=
  Nat.le_antisymm (s v u).shortest.reverse.bound (s.reverse u v).shortest.reverse.bound

theorem Strong.rev_W [Fintype V] (s : Strong D) : W (rev D) = W D := by
  unfold W
  simp_rw [s.rev_dist]
  exact Finset.sum_comm

end Wiener
