import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A finite simple graph uses an ambient type of labels. Only active labels
belong to the graph. At level zero all labels are active. -/
namespace Ratio
open Finset
open scoped Classical
noncomputable section

structure Graph (V : Type) where
  active : V → Prop
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  ne : ∀ {x y}, adj x y → x ≠ y
  live : ∀ {x y}, adj x y → active x

variable {V : Type} {G H : Graph V} {x y z : V} {n m : ℕ}

def Full (G : Graph V) : Prop := ∀ x, G.active x

def complete (V : Type) : Graph V where
  active := fun _ => True
  adj := (· ≠ ·)
  symm := Ne.symm
  ne := id
  live := fun _ => trivial

inductive Walk (G : Graph V) : V → V → ℕ → Prop where
  | refl (u : V) : Walk G u u 0
  | cons {u v w : V} {k : ℕ} : G.adj u v → Walk G v w k → Walk G u w (k+1)

def Reach (G : Graph V) (x y : V) : Prop := ∃ k, Walk G x y k
def Connected (G : Graph V) : Prop :=
  ∀ x y, G.active x → G.active y → Reach G x y

def d (G : Graph V) (x y : V) : ℕ :=
  if h : Reach G x y then Nat.find h else 0

def vertices [Fintype V] (G : Graph V) : Finset V := univ.filter G.active

def mass [Fintype V] (G : Graph V) : ℕ :=
  ∑ x ∈ vertices G, ∑ y ∈ vertices G, d G x y

def W [Fintype V] (G : Graph V) : ℚ := (mass G : ℚ)/2

theorem Walk.one (e : G.adj x y) : Walk G x y 1 := .cons e (.refl y)
theorem Walk.append (p : Walk G x y n) (q : Walk G y z m) : Walk G x z (n+m) := by
  induction p with
  | refl => simpa using q
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih q)
theorem Walk.reverse (p : Walk G x y n) : Walk G y x n := by
  induction p with
  | refl => exact .refl _
  | cons e _ ih => exact ih.append (Walk.one (G.symm e))

theorem Walk.reach (p : Walk G x y n) : Reach G x y := ⟨n,p⟩

theorem Reach.shortest (h : Reach G x y) : Walk G x y (d G x y) := by
  rw [d,dite_eq_left h]
  exact Nat.find_spec h

theorem Walk.bound (p : Walk G x y n) : d G x y ≤ n := by
  rw [d,dite_eq_left p.reach]
  exact Nat.find_min' _ p

theorem Reach.pos (h : Reach G x y) (e : x ≠ y) : 0 < d G x y := by
  have p := h.shortest
  by_contra! a
  rw [Nat.eq_zero_of_le_zero a] at p
  cases p
  exact e rfl

theorem d_self (G : Graph V) (x : V) : d G x x = 0 :=
  Nat.eq_zero_of_le_zero (Walk.refl x).bound

theorem d_symm (G : Graph V) (x y : V) : d G x y = d G y x := by
  by_cases a : Reach G x y
  · exact Nat.le_antisymm a.shortest.reverse.reach.shortest.reverse.bound a.shortest.reverse.bound
  have b : ¬Reach G y x := fun h => a h.shortest.reverse.reach
  simp [d,a,b]

theorem d_absent (a : ¬ G.active x) (y : V) : d G x y = 0 := by
  by_cases e : Reach G x y
  · have w := e.shortest
    generalize d G x y = n at *
    cases w with
    | refl => rfl
    | cons edge _ => exact False.elim (a (G.live edge))
  · simp [d,e]

theorem mass_all [Fintype V] (G : Graph V) :
    mass G = ∑ x, ∑ y, d G x y := by
  rw [mass, vertices, sum_filter]
  apply sum_congr rfl
  intro x _
  split
  · rename_i a
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    split
    · rfl
    · rename_i b
      exact ((d_symm G x y).trans (d_absent b x)).symm
  · rename_i a
    simp [d_absent a]

theorem complete_connected (V : Type) : Connected (complete V) := by
  intro x y _ _
  by_cases e : x = y
  · subst y; exact (Walk.refl _).reach
  exact (Walk.one (G:=complete V) e).reach

theorem complete_dist (e : x ≠ y) : d (complete V) x y = 1 := by
  have w := Walk.one (G:=complete V) e
  exact le_antisymm w.bound (w.reach.pos e)

def Edge (G : Graph V) (e : Finset V) : Prop :=
  ∃ x y, G.adj x y ∧ e = {x,y}

def line (G : Graph V) : Graph (Finset V) where
  active := Edge G
  adj := fun e f => Edge G e ∧ Edge G f ∧ e ≠ f ∧ ∃ x, x ∈ e ∧ x ∈ f
  symm := by
    rintro e f ⟨a,b,c,x,h,k⟩
    exact ⟨b,a,c.symm,x,k,h⟩
  ne := fun h => h.2.2.1
  live := fun h => h.1

/-- Iterate on genuine edges. No carrier is required to be nonempty. -/
def iterMass : ℕ → {V : Type} → [Fintype V] → Graph V → ℕ
  | 0, _, _, G => mass G
  | k+1, _, _, G => iterMass k (line G)

def iterW [Fintype V] (k : ℕ) (G : Graph V) : ℚ := (iterMass k G : ℚ)/2
def R [Fintype V] (k : ℕ) (G : Graph V) : ℚ := iterW k G / W G

def Maximum : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
    ∀ G : Graph V, Full G → Connected G → R k G ≤ R k (complete V)

end
end Ratio
