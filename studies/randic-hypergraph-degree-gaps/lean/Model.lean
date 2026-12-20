import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Randic

open Finset
noncomputable section

abbrev Edge := Finset ℕ
abbrev Graph := Finset Edge

def vertices (E : Graph) := E.biUnion id

def deg (E : Graph) (v : ℕ) := (E.filter (v ∈ ·)).card

def product (E : Graph) (e : Edge) := ∏ v ∈ e, deg E v

def phi (t : ℕ) := 1 / Real.sqrt t + Real.sqrt t

def score (E : Graph) := ∑ e ∈ E, phi (product E e)

def Has (k m : ℕ) (E : Graph) := E.card = m ∧ ∀ e ∈ E, e.card = k

def Legal (k m : ℕ) (V : Finset ℕ) (E : Graph) :=
  V.Nonempty ∧ vertices E ⊆ V ∧ Has k m E

/-- A path with prescribed first and last vertex, using sets U of vertices
and F of edges. Prepending one step requires a fresh vertex and a fresh edge. -/
inductive Path (E : Graph) : ℕ → ℕ → Finset ℕ → Graph → Prop where
  | stop (x : ℕ) : Path E x x {x} ∅
  | step {x y z : ℕ} {U : Finset ℕ} {F : Graph} {e : Edge}
      (rest : Path E y z U F) (he : e ∈ E) (a : x ∈ e) (b : y ∈ e)
      (fresh : x ∉ U) (newEdge : e ∉ F) :
      Path E x z (insert x U) (insert e F)

def Connected (V : Finset ℕ) (E : Graph) :=
  ∀ x ∈ V, ∀ y ∈ V, ∃ U F, Path E x y U F

def Maximum (k m : ℕ) (E : Graph) :=
  Has k m E ∧ ∀ H, Has k m H → score H ≤ score E

def Wins (onlyConnected : Bool) (k m : ℕ) (V : Finset ℕ) (E : Graph) :=
  Legal k m V E ∧ Connected V E ∧
  ∀ W H, Legal k m W H → (onlyConnected = true → Connected W H) → score H ≤ score E

def Balanced (V : Finset ℕ) (E : Graph) :=
  ∀ x ∈ V, ∀ y ∈ V, deg E x ≤ deg E y + 1

def Prediction (k m n : ℕ) (V : Finset ℕ) (E : Graph) :=
  (m = n.choose k → V.card = n ∧ E = V.powersetCard k) ∧
  (n.choose k < m → m < (n+1).choose k → V.card = n+1 ∧ Balanced V E)

def Conjecture (onlyConnected : Bool) :=
  ∀ k m : ℕ, 2 ≤ k → 3 ≤ m → ∀ V E, Wins onlyConnected k m V E →
    ∀ n : ℕ, 0 < n → Prediction k m n V E

variable {E : Graph} {e : Edge} {x k m : ℕ}

theorem member : x ∈ vertices E ↔ ∃ e ∈ E, x ∈ e := by simp [vertices]

theorem inside (he : e ∈ E) : e ⊆ vertices E :=
  fun _ hx => member.mpr ⟨e,he,hx⟩

theorem positive (he : e ∈ E) (hx : x ∈ e) : 0 < deg E x :=
  card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩⟩

theorem bounded (E : Graph) (x : ℕ) : deg E x ≤ E.card :=
  card_filter_le _ _

theorem support (h : Has k m E) (hk : 0 < k) (hm : 0 < m) : (vertices E).Nonempty := by
  obtain ⟨e,a⟩ := card_pos.mp (h.1.symm ▸ hm : 0 < E.card)
  obtain ⟨x,b⟩ := card_pos.mp (show 0 < e.card by rw [h.2 e a]; exact hk)
  exact ⟨x,inside a b⟩

theorem upper (h : Has k m E) : m ≤ (vertices E).card.choose k := by
  have he : E ⊆ (vertices E).powersetCard k :=
    fun e a => mem_powersetCard.mpr ⟨inside a,h.2 e a⟩
  simpa [h.1] using card_le_card he

end
end Randic
