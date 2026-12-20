import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Finset.Union

namespace Detect

open Finset

structure Graph (V : Type) where
  N : V → Finset V
  simple : ∀ x, x ∉ N x
  reverse : ∀ {x y}, x ∈ N y → y ∈ N x

namespace Graph
variable {V : Type} [DecidableEq V] (G : Graph V)

def Cubic := ∀ x, (G.N x).card = 3
def Linear := ∀ ⦃x y⦄, x ≠ y → (G.N x ∩ G.N y).card ≤ 1
def Bip (side : V → Bool) := ∀ ⦃x y⦄, x ∈ G.N y → side x ≠ side y

def seen (S : Finset V) (x : V) := G.N x ∩ S
def diff (S : Finset V) (x y : V) := G.seen S x \ G.seen S y

/-- Theorem 1.1(iii) of Jean and Seo. -/
def DET (S : Finset V) :=
  (∀ x, 2 ≤ (G.seen S x).card) ∧
    ∀ ⦃x y⦄, x ≠ y → 2 ≤ (G.diff S x y).card ∨ 2 ≤ (G.diff S y x).card

def Permits := ∃ S, G.DET S
def Minimum (d : ℕ) := (∃ S, G.DET S ∧ S.card=d) ∧ ∀ S, G.DET S → d ≤ S.card

/-- An even walk of length four. Repetitions are allowed. -/
def Four (x y : V) :=
  ∃ a z b, x ∈ G.N a ∧ z ∈ G.N a ∧ z ∈ G.N b ∧ y ∈ G.N b

def Sparse (S : Finset V) := ∀ ⦃x y⦄, x ∉ S → y ∉ S → G.Four x y → x=y

theorem mem_diff (S : Finset V) (x y z : V) :
    z ∈ G.diff S x y ↔ z ∈ G.N x ∧ z ∈ S ∧ z ∉ G.N y := by
  simp only [diff,seen,mem_sdiff,mem_inter]
  grind

variable {G} {S : Finset V} {x y : V}

omit [DecidableEq V] in
theorem Four.flip (e : G.Four x y) : G.Four y x := by
  obtain ⟨a,z,b,p,q,r,s⟩ := e
  exact ⟨b,z,a,s,r,q,p⟩

omit [DecidableEq V] in
theorem Four.short {a : V} (hx : x ∈ G.N a) (hy : y ∈ G.N a) : G.Four x y :=
  ⟨a,x,a,hx,hx,hx,hy⟩

omit [DecidableEq V] in
theorem Cubic.neighbor (c : G.Cubic) (x : V) : (G.N x).Nonempty :=
  card_pos.mp (by rw [c]; decide)

theorem DET.linear (d : G.DET S) (c : G.Cubic) : G.Linear := by
  have side {a b} (e : 2 ≤ (G.diff S a b).card) : (G.N a ∩ G.N b).card ≤ 1 := by
    have sub : G.diff S a b ⊆ G.N a \ G.N b := by
      intro t m
      have h := (G.mem_diff _ _ _ _).mp m
      exact mem_sdiff.mpr ⟨h.1,h.2.2⟩
    have := card_le_card sub
    have z := card_sdiff_add_card_inter (G.N a) (G.N b)
    rw [c] at z
    omega
  intro a b ne
  rcases d.2 ne with h|h
  · exact side h
  · rw [inter_comm]
    exact side h

theorem DET.shared (d : G.DET S) (c : G.Cubic) {a : V}
    (hx : x ∉ S) (hy : y ∉ S) (a₁ : x ∈ G.N a) (a₂ : y ∈ G.N a) : x=y := by
  have e := card_sdiff_add_card_inter (G.N a) S
  rw [c] at e
  have m := d.1 a
  unfold seen at m
  have p : (G.N a \ S).card ≤ 1 := by omega
  exact card_le_one.mp p _ (mem_sdiff.mpr ⟨a₁,hx⟩) _ (mem_sdiff.mpr ⟨a₂,hy⟩)

theorem DET.small (c : G.Cubic) {a b z : V}
    (hx : x ∉ S) (ax : x ∈ G.N a) (az : z ∈ G.N a) (bz : z ∈ G.N b)
    (e : 2 ≤ (G.diff S a b).card) : x=z := by
  have sub : G.diff S a b ⊆ G.N a :=
    fun y hy => ((G.mem_diff _ _ _ _).mp hy).1
  have w := card_sdiff_add_card_eq_card sub
  rw [c] at w
  have p : (G.N a \ G.diff S a b).card ≤ 1 := by omega
  exact card_le_one.mp p x (mem_sdiff.mpr ⟨ax,fun h => hx ((G.mem_diff _ _ _ _).mp h).2.1⟩)
    z (mem_sdiff.mpr ⟨az,fun h => ((G.mem_diff _ _ _ _).mp h).2.2 bz⟩)

theorem DET.sparse (d : G.DET S) (c : G.Cubic) : G.Sparse S := by
  rintro x y hx hy ⟨a,z,b,ax,az,bz,by'⟩
  by_cases ne : a=b
  · subst b
    exact d.shared c hx hy ax by'
  rcases d.2 ne with e|e
  · have eq := DET.small c hx ax az bz e
    subst z
    exact d.shared c hx hy bz by'
  · have eq := DET.small c hy by' bz az e
    subst z
    exact d.shared c hx hy ax az

end Graph
end Detect
