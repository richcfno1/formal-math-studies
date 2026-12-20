import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Roman

open Finset
open scoped Classical
noncomputable section

def minimum {A : Type*} (P : A → Prop) (w : A → ℕ) :=
  if h : ∃ m, ∃ a, P a ∧ w a=m then Nat.find h else 0

theorem min_le {A : Type*} {P : A → Prop} {w : A → ℕ} {a : A} (h : P a) :
    minimum P w ≤ w a := by
  have z : ∃ m, ∃ b, P b ∧ w b=m := ⟨_,a,h,rfl⟩
  rw [minimum,dite_eq_left z]
  exact Nat.find_min' z ⟨_,h,rfl⟩

theorem optimum {A : Type*} {P : A → Prop} (w : A → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ w a=minimum P w := by
  obtain ⟨a,b⟩ := h
  have z : ∃ m, ∃ b, P b ∧ w b=m := ⟨_,a,b,rfl⟩
  rw [minimum,dite_eq_left z]
  exact Nat.find_spec z

variable {V : Type*}

def NoIso (G : SimpleGraph V) := ∀ x, ∃ y, G.Adj x y
def Dom (G : SimpleGraph V) (S : Finset V) := ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y
def Tot (G : SimpleGraph V) (S : Finset V) := ∀ x, ∃ y ∈ S, G.Adj x y

def QTR (G : SimpleGraph V) (f : V → Fin 3) :=
  (∀ x, f x=0 → ∃ y, G.Adj x y ∧ f y=2) ∧
  ∀ x, f x=2 → ∃ y, G.Adj x y ∧ f y ≠ 0

def meet (G : SimpleGraph V) (x y : V) :=
  ∃ z, (x=z ∨ G.Adj x z) ∧ (y=z ∨ G.Adj y z)

def Pack (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬meet G x y

def Printed (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → meet G x y

def gamma (G : SimpleGraph V) := minimum (Dom G) card
def total (G : SimpleGraph V) := minimum (Tot G) card

variable [Fintype V]

def weight (f : V → Fin 3) := ∑ x, (f x).val
def quasi (G : SimpleGraph V) := minimum (QTR G) weight
def peak (P : Finset V → Prop) := (univ.filter P).sup card
def rho (G : SimpleGraph V) := peak (Pack G)
def printedRho (G : SimpleGraph V) := peak (Printed G)

def Claim (G : SimpleGraph V) (r : ℕ) := gamma G+total G ≤ quasi G+r

theorem inPeak {P : Finset V → Prop} {S : Finset V} (h : P S) :
    #S ≤ peak P := Finset.le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem peakLe {P : Finset V → Prop} {n : ℕ} (h : ∀ S, P S → #S ≤ n) :
    peak P ≤ n := Finset.sup_le fun S t => h S (mem_filter.mp t).2

theorem getDom (G : SimpleGraph V) : ∃ S, Dom G S ∧ #S=gamma G :=
  optimum _ ⟨univ,fun x => Or.inl (mem_univ x)⟩

theorem getTot {G : SimpleGraph V} (h : NoIso G) : ∃ S, Tot G S ∧ #S=total G := by
  apply optimum
  refine ⟨univ,fun x => ?_⟩
  obtain ⟨y,r⟩ := h x
  exact ⟨y,mem_univ _,r⟩

theorem getQTR (G : SimpleGraph V) : ∃ f, QTR G f ∧ weight f=quasi G := by
  apply optimum
  exact ⟨fun _ => 1,fun _ h => by dsimp at h; omega,fun _ h => by dsimp at h; omega⟩

end
end Roman
