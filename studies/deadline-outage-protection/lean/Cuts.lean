import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Unit jobs, protected slots and the exact outage obstruction. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def Schedule (W : J → Finset ℕ) (E : Finset ℕ) (f : J → ℕ) : Prop :=
  Function.Injective f ∧ ∀ j, f j ∈ W j ∧ f j ∉ E

def Feasible (W : J → Finset ℕ) (E : Finset ℕ) : Prop :=
  ∃ f, Schedule W E f

def Robust (W : J → Finset ℕ) (H : Finset ℕ) (b : ℕ) : Prop :=
  ∀ E : Finset ℕ, Disjoint E H → E.card ≤ b → Feasible W E

def slots (W : J → Finset ℕ) (S : Finset J) := S.biUnion W

def Demand (I H : Finset ℕ) (d b : ℕ) : Prop :=
  d + b ≤ I.card ∨ d ≤ (I ∩ H).card

theorem hall : Feasible W E ↔ ∀ S : Finset J, S.card ≤ (slots W S \ E).card := by
  have eq : ∀ S : Finset J, slots W S \ E = S.biUnion (fun j => W j \ E) := by
    intro S
    ext t
    simp [slots]
    exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩
  simp_rw [eq]
  rw [all_card_le_biUnion_card_iff_existsInjective']
  simp [Feasible, Schedule]

omit [Fintype J] in
theorem nominal (h : Robust W H b) : Feasible W ∅ :=
  h _ (by simp) (by simp)

theorem demand_iff {I : Finset ℕ} {d : ℕ} :
    Demand I H d b ↔ ∀ E : Finset ℕ, Disjoint E H → E.card ≤ b → d ≤ (I \ E).card := by
  constructor
  · intro h E he hc
    rcases h with h|h
    · have hi := card_le_card (inter_subset_right (s₁ := I) (s₂ := E))
      have eq := card_sdiff_add_card_inter I E
      omega
    refine h.trans (card_le_card ?_)
    intro t ht
    obtain ⟨a,c⟩ := mem_inter.mp ht
    exact mem_sdiff.mpr ⟨a,fun v => disjoint_left.mp he v c⟩
  intro h
  by_cases hh : d+b ≤ I.card
  · exact Or.inl hh
  have nom := h ∅ (by simp) (by simp)
  simp at nom
  by_contra neg
  have bad : (I ∩ H).card < d := lt_of_not_ge fun v => neg (Or.inr v)
  have eq := card_sdiff_add_card_inter I H
  obtain ⟨E,he,hc⟩ := exists_subset_card_eq (s := I \ H) (n := I.card-d+1) (by omega)
  have dis : Disjoint E H := disjoint_left.mpr fun _ ht => (mem_sdiff.mp (he ht)).2
  have fail := h E dis (by omega)
  rw [card_sdiff_of_subset (he.trans sdiff_subset)] at fail
  omega

theorem cut_test : Robust W H b ↔ ∀ S, Demand (slots W S) H S.card b := by
  constructor
  · exact fun h S => demand_iff.mpr fun E e c => hall.mp (h E e c) S
  exact fun h E e c => hall.mpr fun S => demand_iff.mp (h S) E e c

end Outage
