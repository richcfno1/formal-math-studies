import Shares

noncomputable section
namespace Relay
open Finset

open scoped Classical

/-- A port belongs to one group and one shore. Shut links join different shores of a group. -/
structure Fabric (I V : Type) where
  group : V → I
  onto : Function.Surjective group
  shore : V → V
  weight : V → ℝ
  pos : ∀ a, 0 < weight a
  rate : I → ℝ
  rate_nonneg : ∀ i, 0 ≤ rate i

/-- Endpoint products are multiplied by a symmetric group-pair quota. -/
structure Quota (I : Type) where
  bound : I → I → ℝ
  nonneg : ∀ i j, 0 ≤ bound i j
  sym : ∀ i j, bound i j = bound j i
  diag : ∀ i, bound i i = 0

abbrev Demand (V : Type) := V → V → ℝ
abbrev Flow (V : Type) := V → V → V → V → ℝ
abbrev Plan (I : Type) := I → I → ℝ

variable {I V : Type} [Fintype V] (G : Fabric I V) (Q : Quota I)

def forbidden (a b : V) := G.group a = G.group b ∧ G.shore a ≠ G.shore b

def Admissible (d : Demand V) :=
  (∀ a b, 0 ≤ d a b) ∧ (∀ a b, d a b ≠ 0 → forbidden G a b) ∧
  ∀ a, ∑ b, (d a b + d b a) = G.rate (G.group a)*G.weight a

def sites (i : I) := univ.filter fun a => G.group a = i
def mass (i : I) := ∑ a ∈ sites G i, G.weight a

def target (i : I) := mass G i * G.rate i
def budget (i j : I) := Q.bound i j * mass G i * mass G j

def incident (f : Flow V) (a u v : V) := ∑ b, (f a b u v + f a b v u)

def load (f : Flow V) (u v : V) := ∑ a, incident f a u v

def delta (a u : V) : ℝ := if u = a then 1 else 0

structure Routes (d : Demand V) (f : Flow V) : Prop where
  positive : ∀ a b u v, 0 ≤ f a b u v
  balance : ∀ a b u, ∑ v, (f a b u v - f a b v u) =
    d a b * (delta a u - delta b u)
  avoids : ∀ u v, forbidden G u v → ∀ a b, f a b u v = 0
  capacity : ∀ u v, G.group u ≠ G.group v →
    load f u v ≤ Q.bound (G.group u) (G.group v) * G.weight u * G.weight v

def Routable (d : Demand V) := ∃ f, Routes G Q d f

theorem mem_sites (i : I) (a : V) : a ∈ sites G i ↔ G.group a = i := by
  simp [sites]

theorem mass_pos (i : I) : 0 < mass G i := by
  obtain ⟨a,h⟩ := G.onto i
  exact sum_pos (fun j _ => G.pos j) ⟨a,(mem_sites G i a).mpr h⟩

theorem budget_nonneg (i j : I) : 0 ≤ budget G Q i j :=
  mul_nonneg (mul_nonneg (Q.nonneg _ _) (mass_pos G _).le) (mass_pos G _).le

theorem budget_sym (i j : I) : budget G Q i j = budget G Q j i := by
  unfold budget
  rw [Q.sym i j]
  ring

theorem budget_diag (i : I) : budget G Q i i = 0 := by
  simp [budget,Q.diag]

theorem group_sum [Fintype I] (f : I → V → ℝ) :
    (∑ i, ∑ a ∈ sites G i, f i a) = ∑ a, f (G.group a) a := by
  simp only [sites,sum_filter]
  rw [sum_comm]
  simp

end Relay
