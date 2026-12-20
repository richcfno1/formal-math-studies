import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Generalized triangles with exactly two colors.
A palette is a finite set of colors. The families are indexed, so distinct colors
may have equal edge sets. -/
namespace ColoredF5
open Finset

abbrev Family (V C : Type) := C → Finset (Finset V)
abbrev triples {V : Type} (S : Finset V) := S.powersetCard 3

variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {S : Finset V} {I : Finset C} {H : Family V C}

def total (I : Finset C) (H : Family V C) := ∑ i ∈ I, (H i).card

def partitionBound (n : ℕ) := (n/3)*((n+1)/3)*((n+2)/3)
def claim (n p : ℕ) := max (n.choose 3) (p * partitionBound n)

def distinct (a b c d x : V) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ x ∧ b ≠ c ∧ b ≠ d ∧ b ≠ x ∧
  c ≠ d ∧ c ≠ x ∧ d ≠ x

def Valid (S : Finset V) (I : Finset C) (H : Family V C) :=
  (∀ i ∈ I, H i ⊆ triples S) ∧
  ∀ a b c d x : V, distinct a b c d x →
    ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      {a,b,c} ∈ H i → {a,b,d} ∈ H j → {c,d,x} ∈ H k → #{i,j,k} ≠ 2

def Conjecture23 :=
  ∀ n p : ℕ, 2 ≤ p → ∀ H : Family (Fin n) (Fin p), Valid univ univ H →
    total univ H ≤ claim n p

def star (S : Finset V) (v : V) := (triples S).filter (v ∈ ·)

theorem star_valid (S : Finset V) (v : V) (I : Finset C) :
    Valid S I (fun _ => star S v) := by
  refine ⟨fun _ _ => filter_subset _ _, ?_⟩
  intro a b c d x h i hi j hj k hk p q r
  have hp := (mem_filter.mp p).2
  have hq := (mem_filter.mp q).2
  have hr := (mem_filter.mp r).2
  simp only [mem_insert,mem_singleton] at hp hq hr
  obtain ⟨_,ac,ad,ax,bc,bd,bx,cd,_⟩  := h
  exact False.elim (by grind)

theorem card_star {v : V} (hv : v ∈ S) : #(star S v) = (S.card-1).choose 2 := by
  rw [← card_erase_of_mem hv,← card_powersetCard]
  refine card_bij' (fun e _ => e.erase v) (fun e _ => insert v e) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    obtain ⟨c,d⟩ := mem_powersetCard.mp a
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ c,by rw [card_erase_of_mem b,d]⟩
  · intro e he
    obtain ⟨a,b⟩ := mem_powersetCard.mp he
    have c : v ∉ e := fun h => notMem_erase _ _ (a h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (a.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem c,b]⟩,mem_insert_self ..⟩
  · exact fun _ he => insert_erase (mem_filter.mp he).2
  · intro e he
    exact erase_insert (fun p => notMem_erase _ _ ((mem_powersetCard.mp he).1 p))

omit [DecidableEq C] in
theorem star_size {v : V} (hv : v ∈ S) (I : Finset C) :
    total I (fun _ => star S v) = I.card * (S.card-1).choose 2 := by
  simp [total,card_star hv]

theorem violates {n p : ℕ} (lo : 4 ≤ n) (hi : n ≤ 9) (hp : n < 3*p) :
    ∃ H : Family (Fin n) (Fin p), Valid univ univ H ∧ claim n p < total univ H := by
  let v : Fin n := ⟨0,by omega⟩
  refine ⟨_,star_valid _ v _,?_⟩
  rw [star_size (mem_univ v)]
  simp only [card_univ,Fintype.card_fin]
  interval_cases n <;> norm_num [claim, partitionBound,Nat.choose] <;> omega

theorem counterexample : ¬ Conjecture23 := by
  intro h
  obtain ⟨H,s,e⟩ := violates (n := 9) (p := 4) (by decide) (by decide) (by decide)
  exact not_lt_of_ge (h 9 4 (by decide) H s) e

end ColoredF5
