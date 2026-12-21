import CodeRaw
import Mathlib.Combinatorics.Hall.Finite

/-! # Removing one incidence from each row and each column -/

namespace Amplify

open Finset
variable {m t : ℕ}

/-- A positive regular square array has a matching by double counting. -/
theorem code_matching (S : Fin m → Finset (Fin m)) (ht : 0 < t)
    (hr : ∀ a, (S a).card = t)
    (hc : ∀ j, (univ.filter fun a => j ∈ S a).card = t) :
    ∃ f : Fin m → Fin m, Function.Injective f ∧ ∀ a, f a ∈ S a := by
  apply (all_card_le_biUnion_card_iff_existsInjective' S).mp
  intro R
  have hrow (a : Fin m) (ha : a ∈ R) :
      (∑ j ∈ R.biUnion S, if j ∈ S a then 1 else 0) = t := by
    have hs : S a ⊆ R.biUnion S := fun j hj => mem_biUnion.mpr ⟨a, ha, hj⟩
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr hs, hr]
  have hcol (j : Fin m) : (∑ a ∈ R, if j ∈ S a then 1 else 0) ≤ t := by
    rw [sum_boole, Nat.cast_id]
    exact (card_le_card (filter_subset_filter _ (subset_univ R))).trans_eq (hc j)
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    _ = ∑ _a ∈ R, t := by simp
    _ = ∑ a ∈ R, ∑ j ∈ R.biUnion S, if j ∈ S a then 1 else 0 :=
      sum_congr rfl fun a ha => (hrow a ha).symm
    _ = ∑ j ∈ R.biUnion S, ∑ a ∈ R, if j ∈ S a then 1 else 0 := sum_comm
    _ ≤ ∑ _j ∈ R.biUnion S, t := sum_le_sum fun j _ => hcol j
    _ = _ := by simp

theorem code_erase_column (S : Fin m → Finset (Fin m))
    (hc : ∀ j, (univ.filter fun a => j ∈ S a).card = t)
    (f : Fin m → Fin m) (hf : Function.Injective f) (hm : ∀ a, f a ∈ S a)
    (j : Fin m) :
    (univ.filter fun a => j ∈ (S a).erase (f a)).card = t - 1 := by
  obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hf j
  have he : (univ.filter fun b => f a ∈ (S b).erase (f b)) =
      (univ.filter fun b => f a ∈ S b).erase a := by
    ext b
    simp only [mem_filter, mem_erase, mem_univ, true_and, ne_eq, hf.eq_iff]
    rw [eq_comm (a := a) (b := b)]
  have ha : a ∈ univ.filter fun b => f a ∈ S b := mem_filter.mpr ⟨mem_univ _, hm a⟩
  rw [he, card_erase_of_mem ha, hc]

/-- A one-sided difference can gain or lose at most one position. -/
theorem code_erase_pair {α : Type} [DecidableEq α] (A B : Finset α) (a b : α) :
    (A \ B).card ≤ (A.erase a \ B.erase b).card + 1 ∧
    (A.erase a \ B.erase b).card ≤ (A \ B).card + 1 := by
  constructor
  · refine le_trans (card_le_card ?_) (card_insert_le a _)
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_sdiff.mp hx
    by_cases h : x = a
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨h, hxA⟩, fun hb => hxB (mem_erase.mp hb).2⟩))
  · refine le_trans (card_le_card ?_) (card_insert_le b _)
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_sdiff.mp hx
    by_cases h : x = b
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
      ⟨(mem_erase.mp hxA).2, fun hb => hxB (mem_erase.mpr ⟨h, hb⟩)⟩))

theorem code_erase_majority {α : Type} [DecidableEq α] (A B C : Finset α) (a b c : α) :
    (((A ∩ B) ∪ (A ∩ C)) ∪ (B ∩ C)).card ≤
      (((A.erase a ∩ B.erase b) ∪ (A.erase a ∩ C.erase c)) ∪
        (B.erase b ∩ C.erase c)).card + 3 := by
  let T := ((A.erase a ∩ B.erase b) ∪ (A.erase a ∩ C.erase c)) ∪
    (B.erase b ∩ C.erase c)
  have hsub : ((A ∩ B) ∪ (A ∩ C)) ∪ (B ∩ C) ⊆ insert a (insert b (insert c T)) := by
    intro x hx
    rw [mem_insert, mem_insert, mem_insert]
    by_cases ha : x = a
    · exact Or.inl ha
    by_cases hb : x = b
    · exact Or.inr (Or.inl hb)
    by_cases hc : x = c
    · exact Or.inr (Or.inr (Or.inl hc))
    refine Or.inr (Or.inr (Or.inr ?_))
    simpa only [T, mem_union, mem_inter, mem_erase, ha, hb, hc, ne_eq,
      not_false_eq_true, true_and] using hx
  have h₁ := card_insert_le c T
  have h₂ := card_insert_le b (insert c T)
  have h₃ := card_insert_le a (insert b (insert c T))
  have h₄ := card_le_card hsub
  change _ ≤ T.card + 3
  omega

/-- Arbitrarily large odd square arrays with a strict half-frequency margin.
The three-row estimate bounds the number of singleton hits in larger row sets. -/
theorem codes (N : ℕ) (hn : 1 ≤ N) :
    ∃ m h : ℕ, 2*N+1 ≤ m ∧ m ≤ 8*N ∧ m = 2 * h + 1 ∧
      ∃ S : Fin m → Finset (Fin m),
        (∀ a, (S a).card = h) ∧
        (∀ j, (univ.filter fun a => j ∈ S a).card = h) ∧
        (∀ a b, a ≠ b → m ≤ 8 * (S a \ S b).card) ∧
        (∀ a b, (S a \ S b).card + (S b \ S a).card ≤ h + 3) ∧
        (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
          h ≤ (((S a ∩ S b) ∪ (S a ∩ S c)) ∪ (S b ∩ S c)).card + 2) := by
  obtain ⟨m, t, hN, hU, hm, ht, A, hr, hc, hp, h₃⟩ := code_raw N hn
  obtain ⟨f, hf, hmem⟩ := code_matching A (by omega : 0 < t) hr hc
  refine ⟨m, t - 1, hN, hU, by omega, fun a => (A a).erase (f a),
    ?_, code_erase_column A hc f hf hmem, ?_, ?_, ?_⟩
  · intro a
    rw [card_erase_of_mem (hmem a), hr]
  · intro a b hab
    have h := hp a b hab
    have he := (code_erase_pair (A a) (A b) (f a) (f b)).1
    dsimp only
    omega
  · intro a b
    by_cases he : a = b
    · subst b
      simp
    have h := hp a b he
    have h' := hp b a (Ne.symm he)
    have he₁ := (code_erase_pair (A a) (A b) (f a) (f b)).2
    have he₂ := (code_erase_pair (A b) (A a) (f b) (f a)).2
    dsimp only
    omega
  · intro a b c _ _ _
    have h := h₃ a b c
    have he := code_erase_majority (A a) (A b) (A c) (f a) (f b) (f c)
    dsimp only
    omega

end Amplify
