import Mathlib.Algebra.BigOperators.Ring.Finset
import HeavyDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Amplify

open Finset
noncomputable section

variable {I Ω : Type} [Fintype I] [DecidableEq I] [DecidableEq Ω]

def parts (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  (univ : Finset I).powerset.filter fun t => 2 ≤ t.card

def pool (G : Finset I → Finset Ω) : Finset Ω :=
  ((parts I).biUnion G) ∪ (univ.biUnion fun i => G {i})

theorem pool_mem (G : Finset I → Finset Ω) (x : Ω) :
    x ∈ pool G ↔ ∃ T : Finset I, T.Nonempty ∧ x ∈ G T := by
  simp only [pool, parts, mem_union, mem_biUnion, mem_filter, mem_powerset, subset_univ,
    true_and, mem_univ]
  constructor
  · rintro (⟨t,h,hx⟩|⟨i,hx⟩)
    · exact ⟨t,card_pos.mp (by omega),hx⟩
    · exact ⟨{i},singleton_nonempty i,hx⟩
  rintro ⟨t,ht,hx⟩
  have hp := card_pos.mpr ht
  by_cases e : t.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    exact .inr ⟨i,hx⟩
  exact .inl ⟨t,by omega,hx⟩

theorem pool_lower (G : Finset I → Finset Ω) {N : ℕ}
    (hs : ∀ i, (G {i}).card = N)
    (hd : ∀ i j, i ≠ j → Disjoint (G {i}) (G {j})) :
    Fintype.card I * N ≤ (pool G).card := by
  have d : ((univ : Finset I) : Set I).PairwiseDisjoint (fun i => G {i}) :=
    fun i _ j _ => hd i j
  have h := card_le_card (subset_union_right (s₁ := (parts I).biUnion G)
    (s₂ := univ.biUnion fun i => G {i}))
  rw [card_biUnion d] at h
  simpa [hs,pool] using h

theorem mixed_small (G : Finset I → Finset Ω) {N : ℕ}
    (hm : ∀ T : Finset I, 2 ≤ T.card → 4 * 2 ^ Fintype.card I * (G T).card ≤ N) :
    4 * ((parts I).biUnion G).card ≤ N := by
  have count : (parts I).card ≤ 2 ^ Fintype.card I := by
    unfold parts
    simpa using card_filter_le (univ : Finset I).powerset (fun t => 2 ≤ t.card)
  apply (Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := Fintype.card I)))
  calc
    _ ≤ 2 ^ Fintype.card I * (4 * ∑ t ∈ parts I, (G t).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
    _ = ∑ t ∈ parts I, 4 * 2 ^ Fintype.card I * (G t).card := by
      rw [← mul_sum]
      ring
    _ ≤ ∑ _t ∈ parts I, N := sum_le_sum fun t ht => hm t (mem_filter.mp ht).2
    _ ≤ _ := by simpa using Nat.mul_le_mul_right N count

theorem pool_rare (G : Finset I → Finset Ω) {N : ℕ}
    (hn : 0 < N) (hl : Fintype.card I * N ≤ (pool G).card)
    (hm : 4 * ((parts I).biUnion G).card ≤ N)
    (P : Ω → Prop) [DecidablePred P]
    (hb : 2 * (∑ i, ((G {i}).filter P).card) + N ≤ Fintype.card I * N) :
    2 * ((pool G).filter P).card < (pool G).card := by
  have h : ((pool G).filter P).card ≤ ((parts I).biUnion G).card +
      ∑ i, ((G {i}).filter P).card := by
    unfold pool
    rw [filter_union,filter_biUnion univ]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _) card_biUnion_le)
  omega

end
end Amplify
