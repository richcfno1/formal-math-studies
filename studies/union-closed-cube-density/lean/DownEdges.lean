import Cube

/-! # Three bounds on the number of internal edges in a downset

Every edge has exactly one upper endpoint. Thus a member of cardinality
k contributes exactly k edges. Splitting a downset into two sections
adds one edge for each member of the smaller section.
-/

namespace Trigger
open Finset
noncomputable section

variable {α : Type} [LinearOrder α]

theorem down_edges (V : Finset α) (D : Finset (Finset α)) (hd : D ⊆ V.powerset)
    (h : ∀ z ∈ D, ∀ t : Finset α, t ⊆ z → t ∈ D) :
    let m := (D.card : ℝ)
    let e := ∑ z ∈ D, (z.card : ℝ)
    2 * e ≤ m * (m - 1) ∧ 4 * e ≤ m * m ∧ 8 * e ≤ 4 * m + m * m := by
  induction V using Finset.induction_on generalizing D with
  | empty =>
    have hz : (∑ z ∈ D, (z.card : ℝ)) = 0 := by
      refine sum_eq_zero fun z h => ?_
      rw [subset_empty.mp (mem_powerset.mp (hd h))]
      simp
    dsimp only
    rw [hz]
    by_cases hp : D.card = 0
    · simp [hp]
    · have hp' : (1 : ℝ) ≤ D.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
      have hn : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
      simp only [mul_zero]
      exact ⟨mul_nonneg hn (sub_nonneg.mpr hp'), mul_nonneg hn hn,
        add_nonneg (mul_nonneg (by norm_num) hn) (mul_nonneg hn hn)⟩
  | insert i V hi ih =>
    let A := V.powerset.filter fun z => z ∈ D
    let B := V.powerset.filter fun z => insert i z ∈ D
    have ha : A ⊆ V.powerset := filter_subset _ _
    have hb : B ⊆ V.powerset := filter_subset _ _
    have hba : B ⊆ A := by
      intro z hz
      obtain ⟨hv, hm⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hv, h _ hm _ (subset_insert i z)⟩
    have hA : ∀ z ∈ A, ∀ t : Finset α, t ⊆ z → t ∈ A := by
      intro z hz t ht
      obtain ⟨hv, hm⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp hv)), h _ hm _ ht⟩
    have hB : ∀ z ∈ B, ∀ t : Finset α, t ⊆ z → t ∈ B := by
      intro z hz t ht
      obtain ⟨hv, hm⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp hv)),
        h _ hm _ (insert_subset_insert i ht)⟩
    have hD : D = A ∪ B.image (insert i) := by
      ext z
      rw [mem_union]
      constructor
      · intro hz
        have he := subset_insert_iff.mp (mem_powerset.mp (hd hz))
        by_cases hiz : i ∈ z
        · exact .inr (mem_image.mpr ⟨z.erase i, mem_filter.mpr
            ⟨mem_powerset.mpr he, by rwa [insert_erase hiz]⟩, insert_erase hiz⟩)
        · rw [erase_eq_of_notMem hiz] at he
          exact .inl (mem_filter.mpr ⟨mem_powerset.mpr he, hz⟩)
      · rintro (hz | hz)
        · exact (mem_filter.mp hz).2
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
          exact (mem_filter.mp ht).2
    have hdis : Disjoint A (B.image (insert i)) := by
      refine disjoint_left.mpr fun z hz ht => ?_
      obtain ⟨t, _, rfl⟩ := mem_image.mp ht
      exact hi (mem_powerset.mp (ha hz) (mem_insert_self i t))
    have hinj : Set.InjOn (fun z : Finset α => insert i z) ↑B := by
      intro s hs t ht he
      have he' := congrArg (fun a : Finset α => a.erase i) he
      simpa only [erase_insert (notMem_mono (mem_powerset.mp (hb hs)) hi),
        erase_insert (notMem_mono (mem_powerset.mp (hb ht)) hi)] using he'
    have hc : D.card = A.card + B.card := by
      rw [hD, card_union_of_disjoint hdis, card_image_of_injOn hinj]
    have he : (∑ z ∈ D, (z.card : ℝ)) =
        (∑ z ∈ A, (z.card : ℝ)) + (∑ z ∈ B, (z.card : ℝ)) + B.card := by
      rw [hD, sum_union hdis, sum_image hinj, add_assoc]
      apply congrArg (_ + ·)
      calc
        _ = ∑ z ∈ B, ((z.card : ℝ) + 1) := by
          refine sum_congr rfl fun z hz => ?_
          rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp (hb hz)) hi)]
          push_cast
          rfl
        _ = _ := by simp [sum_add_distrib]
    obtain ⟨a₁, a₂, a₃⟩ := ih A ha hA
    obtain ⟨b₁, b₂, b₃⟩ := ih B hb hB
    dsimp only
    rw [hc, Nat.cast_add, he]
    have hle : (B.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hba
    have na : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have nb : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hab : (B.card : ℝ) ≤ A.card * (B.card : ℝ) := by
      by_cases h0 : A.card = 0
      · rw [h0, Nat.cast_zero] at hle ⊢
        rwa [zero_mul]
      · have hp : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        exact le_mul_of_one_le_left nb hp
    have first : 2 * ((∑ z ∈ A, (z.card : ℝ)) + (∑ z ∈ B, (z.card : ℝ)) + B.card) ≤
        ((A.card : ℝ) + B.card) * ((A.card : ℝ) + B.card - 1) := by
      linarith only [a₁, b₁, hab]
    refine ⟨first, ?_, ?_⟩
    · by_cases h2 : 2 ≤ A.card
      · have hp : (2 : ℝ) ≤ A.card := by exact_mod_cast h2
        linarith only [a₂, b₂, mul_le_mul_of_nonneg_right hp nb]
      · have hp : (A.card : ℝ) ≤ 1 := by
          exact_mod_cast show A.card ≤ 1 by omega
        have hsum : (A.card : ℝ) + B.card ≤ 2 := by linarith only [hp, hle]
        linarith only [first, mul_le_mul_of_nonneg_right hsum (add_nonneg na nb)]
    · rcases le_total (4 : ℝ) A.card with h4 | h4
      · linarith only [a₃, b₃, mul_le_mul_of_nonneg_right h4 nb]
      · have hdiff : (A.card : ℝ) - B.card ≤ 4 := by linarith only [h4, nb]
        linarith only [a₂, b₂, mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hle)]

end
end Trigger
