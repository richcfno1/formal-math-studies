import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

namespace Amplify
open Finset
noncomputable section

variable {m h : ℕ}

/-- Replicate a support in its own copy of the index set and repeat each
marked position w times. -/
def switches (S : Fin m → Finset (Fin m)) (r w : ℕ) (i : Fin r × Fin m) :
    Finset ((Fin r × Fin m) × Fin w) :=
  ({i.1} ×ˢ S i.2) ×ˢ univ

theorem switch_card (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (hh : ∀ a, (S a).card = h) (i : Fin r × Fin m) :
    (switches S r w i).card = h * w := by
  simp [switches, hh]

theorem switch_degree (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (d : (Fin r × Fin m) × Fin w) :
    (univ.filter fun i => d ∈ switches S r w i).card ≤ m := by
  have hs : (univ.filter fun i => d ∈ switches S r w i) ⊆
      ({d.1.1} ×ˢ (univ : Finset (Fin m))) := by
    intro i hi
    have h := (mem_product.mp (mem_product.mp (mem_filter.mp hi).2).1).1
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_singleton.mp h).symm, mem_univ _⟩
  simpa using card_le_card hs

/-- The second index marks many new positions. Within one copy this uses
the distance condition, and distinct copies have disjoint positions. -/
theorem switch_union (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (hh : ∀ a, (S a).card = h) (hm : m ≤ 8 * h)
    (hd : ∀ a b, a ≠ b → m ≤ 8 * (S a \ S b).card)
    {T : Finset (Fin r × Fin m)} (ht : 2 ≤ T.card) :
    h * w + m * (w / 8) ≤ (T.biUnion (switches S r w)).card := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp ht
  let C := if i.1 = j.1 then S i.2 else ∅
  let B := S j.2 \ C
  let E : Finset ((Fin r × Fin m) × Fin w) := ({j.1} ×ˢ B) ×ˢ univ
  have hB : m ≤ 8 * B.card := by
    by_cases he : i.1 = j.1
    · have hn : j.2 ≠ i.2 := fun eq => hij (Prod.ext he eq.symm)
      simpa only [B, C, ite_eq_left he] using hd j.2 i.2 hn
    · simpa [B, C, he, hh] using hm
  have hE : m * (w / 8) ≤ E.card := by
    simp only [E, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
    calc
      _ ≤ 8 * B.card * (w / 8) := Nat.mul_le_mul_right _ hB
      _ = B.card * (8 * (w / 8)) := by rw [Nat.mul_comm 8, Nat.mul_assoc]
      _ ≤ B.card * w := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hsub : E ⊆ switches S r w j := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := mem_product.mp hd
    obtain ⟨h₃, h₄⟩ := mem_product.mp h₁
    exact mem_product.mpr ⟨mem_product.mpr ⟨h₃, (mem_sdiff.mp h₄).1⟩, h₂⟩
  have hdis : Disjoint (switches S r w i) E := by
    refine disjoint_left.mpr fun d hdi hde => ?_
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_product.mp hdi).1
    obtain ⟨h₃, h₄⟩ := mem_product.mp (mem_product.mp hde).1
    have he := (mem_singleton.mp h₁).symm.trans (mem_singleton.mp h₃)
    apply (mem_sdiff.mp h₄).2
    simpa only [C, ite_eq_left he] using h₂
  calc
    _ ≤ (switches S r w i).card + E.card := by
      rw [switch_card S r w hh]
      exact Nat.add_le_add_left hE _
    _ = (switches S r w i ∪ E).card := (card_union_of_disjoint hdis).symm
    _ ≤ _ := card_le_card (union_subset (subset_biUnion_of_mem _ hi)
      (hsub.trans (subset_biUnion_of_mem _ hj)))

end
end Amplify
