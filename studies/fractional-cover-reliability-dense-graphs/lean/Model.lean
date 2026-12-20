import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

abbrev Label (V : Type) := V → Fin 3

variable {V : Type}

def Cover (G : SimpleGraph V) (c : Label V) :=
  ∀ x y, G.Adj x y → 2 ≤ (c x).val + (c y).val

def Domain (p q : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ 1
def Interior (p q : ℝ) := 0 < p ∧ 0 < q ∧ p+q < 1

theorem Interior.valid {p q : ℝ} (h : Interior p q) : Domain p q :=
  ⟨h.1.le,h.2.1.le,h.2.2.le⟩

variable [Fintype V]

def mult (c : Label V) (i : Fin 3) := (Finset.univ.filter (fun x => c x = i)).card

def weight (p q : ℝ) (c : Label V) :=
  p ^ mult c 2 * q ^ mult c 1 * (1-p-q) ^ mult c 0

def valid (G : SimpleGraph V) := Finset.univ.filter (Cover G)

def prob (G : SimpleGraph V) (p q : ℝ) := ∑ c ∈ valid G, weight p q c

def Class (G : SimpleGraph V) (m : ℕ) := G.Connected ∧ G.edgeFinset.card = m

def Best (G : SimpleGraph V) (m : ℕ) :=
  Class G m ∧ ∀ (H : SimpleGraph V), Class H m →
    ∀ p q : ℝ, Domain p q → prob H p q ≤ prob G p q

def First {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∀ i j k l : Fin n, i < j → k < l → (i < k ∨ (i=k ∧ j < l)) → G.Adj k l → G.Adj i j

def Conjecture := ∀ n m : ℕ, 0 < n → 0 < m → n-1 ≤ m → m ≤ n.choose 2 →
  ∃ G : SimpleGraph (Fin n), First G ∧ Best G m ∧
    ∀ H : SimpleGraph (Fin n), Best H m → Nonempty (G ≃g H)

theorem counts (c : Label V) : mult c 0 + mult c 1 + mult c 2 = Fintype.card V := by
  have k (x : V) : (if c x=0 then 1 else 0) + (if c x=1 then 1 else 0) +
      (if c x=2 then 1 else 0) = 1 := by
    generalize c x = y
    fin_cases y <;> decide
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => k x)
  simpa [Finset.sum_add_distrib,Finset.sum_boole,mult] using t

theorem weightPos {p q : ℝ} (h : Domain p q) (c : Label V) : 0 ≤ weight p q c := by
  obtain ⟨u,v,w⟩ := h
  have l : 0 ≤ 1-p-q := by linarith
  unfold weight
  positivity

theorem oneLabel (c : Label V) : mult c 1=0 ↔ ∀ v, c v ≠ 1 := by
  simp [mult,Finset.filter_eq_empty_iff]

theorem validCount (G : SimpleGraph V) : (valid G).card ≤ 3 ^ Fintype.card V := by
  simpa [Label,Fintype.card_fun] using Finset.card_le_univ (valid G)

theorem complement (G : SimpleGraph V) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  have a : Disjoint G.edgeFinset Gᶜ.edgeFinset := disjoint_edgeFinset.mpr disjoint_compl_right
  rw [← Finset.card_union_of_disjoint a,← edgeFinset_sup,
    (edgeFinset_inj (G₁:=G ⊔ Gᶜ) (G₂:=⊤)).mpr sup_compl_eq_top,
    card_edgeFinset_top_eq_card_choose_two]

end
end FRel
