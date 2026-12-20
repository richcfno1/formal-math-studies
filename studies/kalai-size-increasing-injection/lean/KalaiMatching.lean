import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# A counting obstruction to Kalai's strict size-increasing matching

The counterexample is easier to check on the family of complements G.
An injection on the original family would give an injection on G that
strictly decreases cardinalities, by conjugation with complementation.
-/
namespace Kalai

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Every member missing x is assigned a distinct, larger member containing x. -/
def Larger (F : Finset (Finset α)) (x : α) : Prop :=
  ∃ f : Finset α → Finset α,
    Set.InjOn f {S | S ∈ F ∧ x ∉ S} ∧
    ∀ S ∈ F, x ∉ S → f S ∈ F ∧ x ∈ f S ∧ S.card < (f S).card

/-- The members containing x up through size k would have to fit inside
the members missing x strictly below size k. -/
theorem obstruct {G : Finset (Finset α)} {x : α} {k : ℕ}
    (h : (G.filter fun S => x ∉ S ∧ S.card < k).card <
      (G.filter fun S => x ∈ S ∧ S.card ≤ k).card) :
    ¬ Larger (G.image fun S => Sᶜ) x := by
  rintro ⟨f, inj, hf⟩
  apply (not_le_of_gt h)
  apply Finset.card_le_card_of_injOn (fun S => (f Sᶜ)ᶜ)
  · intro S hs
    obtain ⟨hg, hx, hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hm, hy, hc⟩ :=
      hf Sᶜ (Finset.mem_image_of_mem (fun T => Tᶜ) hg) (by simp [hx])
    obtain ⟨T, ht, he⟩ := Finset.mem_image.mp hm
    rw [← he] at hy hc
    change (f Sᶜ)ᶜ ∈ G.filter (fun U => x ∉ U ∧ U.card < k)
    rw [← he, compl_compl]
    have hS := Finset.card_compl_add_card S
    have hT := Finset.card_compl_add_card T
    exact Finset.mem_filter.mpr ⟨ht, Finset.mem_compl.mp hy, by omega⟩
  · intro S hs T ht he
    obtain ⟨hsG, hsx, _⟩ := Finset.mem_filter.mp hs
    obtain ⟨htG, htx, _⟩ := Finset.mem_filter.mp ht
    apply compl_injective
    exact inj (x₁ := Sᶜ) (x₂ := Tᶜ)
      ⟨Finset.mem_image_of_mem _ hsG, by simp [hsx]⟩
      ⟨Finset.mem_image_of_mem _ htG, by simp [htx]⟩ (compl_injective he)

/-- Complementation turns intersection closure into union closure. -/
theorem dual {G : Finset (Finset α)} (cl : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G) :
    ∀ S ∈ (G.image fun S => Sᶜ), ∀ T ∈ (G.image fun S => Sᶜ),
      S ∪ T ∈ (G.image fun S => Sᶜ) := by
  intro S hs T ht
  obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨A ∩ B, cl A ha B hb, Finset.compl_inter A B⟩

/-- Estimate the total number of small sets by counting each size separately. -/
theorem smallBound (n : ℕ) :
    ((Finset.univ : Finset (Finset α)).filter fun S => S.card ≤ n).card ≤
      ∑ j ∈ Finset.range (n+1), (Fintype.card α).choose j := by
  let classes := fun j => Finset.powersetCard j (Finset.univ : Finset α)
  refine (Finset.card_le_card (t := (Finset.range (n+1)).biUnion classes) ?_).trans ?_
  · intro S hs
    have hk := (Finset.mem_filter.mp hs).2
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  · simpa only [classes, Finset.card_powersetCard, Finset.card_univ] using
      (Finset.card_biUnion_le (s := Finset.range (n+1)) (t := classes))

end Kalai

namespace Kalai

/-- Kalai's question, stated with an injection whose domain and codomain
are exactly the two subfamilies. -/
def HasInjection {α : Type} (F : Finset (Finset α)) (x : α) : Prop :=
  ∃ f : {S : Finset α // S ∈ F ∧ x ∉ S} ↪ {T : Finset α // T ∈ F ∧ x ∈ T},
    ∀ S, S.val.card < (f S).val.card

theorem extend_map {α : Type} {F : Finset (Finset α)} {x : α}
    (h : HasInjection F x) : Larger F x := by
  classical
  obtain ⟨f,hf⟩ := h
  let g := fun S : Finset α => if hS : S ∈ F ∧ x ∉ S then (f ⟨S,hS⟩).val else ∅
  refine ⟨g, ?_, ?_⟩
  · intro S hs T ht e
    change S ∈ F ∧ x ∉ S at hs
    change T ∈ F ∧ x ∉ T at ht
    simp only [g, dite_eq_left hs, dite_eq_left ht] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))
  · intro S hs hx
    have hS : S ∈ F ∧ x ∉ S := ⟨hs,hx⟩
    simp only [g, dite_eq_left hS]
    exact ⟨(f ⟨S,hS⟩).property.1, (f ⟨S,hS⟩).property.2, hf ⟨S,hS⟩⟩

end Kalai
