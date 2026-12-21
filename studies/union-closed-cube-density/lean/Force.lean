import Weights
import Cube

/-! # A single-root obstruction on every nonempty block

Use the closure of the complements of all rows. On a fixed block, an internal
row already suffices to exclude an input from a trigger event. This one-way
inclusion lets us use the same closure for every block.
-/

namespace Trigger
open Finset
noncomputable section

variable {α : Type} [LinearOrder α]

/-- Count the relative complements of the rows of A together with the up-set U. -/
theorem force_card {V : Finset α} {A U : Finset (Finset α)}
    (ha : A ⊆ V.powerset) (hu : U ⊆ V.powerset)
    (hd : ∀ s ∈ A, V \ s ∉ U) :
    (A.card : ℝ) + U.card ≤ (2 : ℝ) ^ V.card := by
  let B := A.image (fun s => V \ s)
  have hb : B ⊆ V.powerset := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr sdiff_subset
  have hdis : Disjoint B U := by
    refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact hd _ hs
  have hsize : B.card = A.card := by
    apply card_image_of_injOn
    intro s hs t ht he
    have h := congrArg (fun x => V \ x) he
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (ha hs)),
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp (ha ht))] using h
  have hle := card_le_card (union_subset hb hu)
  rw [card_union_of_disjoint hdis, hsize, card_powerset] at hle
  exact_mod_cast hle

variable [Fintype α] {F : Finset (Finset α)}

def forceClosure (F : Finset (Finset α)) : Finset α → Finset α :=
  refineBy (fun _ => univ) (F.image fun x => xᶜ)

omit [LinearOrder α] in
theorem force_top_closed : ClosedMap (fun _ : Finset α => univ) :=
  ⟨subset_univ, fun _ _ _ => Subset.rfl, fun _ => rfl⟩

theorem force_closed (F : Finset (Finset α)) : ClosedMap (forceClosure F) :=
  refine_closed force_top_closed _

/-- Intersections with closed rows preserve the complemented family. -/
theorem force_stable (hu : UC F) (H : Finset (Finset α))
    (hh : H = F.image fun x => xᶜ) :
    (∀ x ∈ H, ∀ y ∈ H, x ∩ y ∈ H) ∧
    (∀ x ∈ H, ∀ y ∈ rows (forceClosure F), x ∩ y ∈ H) := by
  have hi : ∀ x ∈ H, ∀ y ∈ H, x ∩ y ∈ H := by
    rw [hh]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a ∪ b, hu _ ha _ hb, compl_union _ _⟩
  refine ⟨hi, ?_⟩
  have hcut := refine_cut force_top_closed H hi (by
    intro x hx y hy
    have he : univ = y := (mem_filter.mp hy).2
    rwa [← he, inter_univ])
  rw [show refineBy (fun _ => univ) H = forceClosure F by rw [hh]; rfl] at hcut
  intro x hx y hy
  have hxc : x ∈ rows (forceClosure F) := (mem_filter.mp (hcut.symm ▸ hx :
    x ∈ (rows (forceClosure F)).filter (fun s => ∃ t ∈ H, s ⊆ t))).1
  rw [← hcut]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, x, hx, inter_subset_left⟩
  have hc := force_closed F
  apply Subset.antisymm _ (hc.1 _)
  apply subset_inter
  · exact (hc.2.1 _ x inter_subset_left).trans (subset_of_eq (mem_filter.mp hxc).2)
  · exact (hc.2.1 _ y inter_subset_right).trans (subset_of_eq (mem_filter.mp hy).2)

/-- The sum of scores on complemented rows is positive on a nonempty block. -/
theorem force_positive (hr : Scarce F) {K : Finset α} (hk : K.Nonempty) :
    0 < ∑ s ∈ F.image (fun x => xᶜ), score (bit K) s := by
  have hinj : Set.InjOn (fun x : Finset α => xᶜ) ↑F :=
    fun _ _ _ _ h => compl_injective h
  rw [sum_image hinj]
  have he (x : Finset α) : score (bit K) xᶜ = ∑ i ∈ K, (1 - 2 * bit x i) := by
    rw [score_bits]
    have hs : K = univ.filter fun i => i ∈ K := by simp
    conv_rhs => rw [hs, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ K <;> by_cases hx : i ∈ x <;> norm_num [bit, hi, hx]
  simp only [he]
  rw [sum_comm]
  refine sum_pos (fun i _ => ?_) hk
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, sub_pos]
  simp only [bit, sum_boole]
  exact_mod_cast hr i

/-- An upper test at a point of zero weight always has nonnegative score. -/
theorem force_outside {K : Finset α} {j : α} (hj : j ∉ K)
    {A : Finset (Finset α)} (ha : A ⊆ (univ.erase j).powerset)
    (hu : upperOn (univ.erase j) A) : 0 ≤ ∑ s ∈ A, score (bit K) s := by
  let g := fun s => if s ∈ A then (1 : ℝ) else 0
  have hm : ∀ s ∈ (univ.erase j).powerset, ∀ t ∈ (univ.erase j).powerset,
      s ⊆ t → g s ≤ g t := by
    intro s _ t ht hst
    by_cases hs : s ∈ A
    · simp [g, hs, hu _ hs _ ht hst]
    · unfold g
      rw [ite_eq_right hs]
      split <;> norm_num
  have eq := jump_score (bit K) j g hm
  have hz : bit K j = 0 := ite_eq_right hj
  have rid : (∑ s ∈ (univ.erase j).powerset, g s * score (bit K) s) =
      ∑ s ∈ A, score (bit K) s := by
    simp only [g, ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr ha]
  rw [rid, hz, zero_mul, add_zero] at eq
  rw [← eq]
  exact sum_nonneg fun i _ => mul_nonneg (by unfold bit; split <;> norm_num)
    (sum_nonneg fun _ _ => le_max_right _ _)

/-- An internal row through j cannot avoid the block part of a forcing row. -/
theorem force_exclude (K : Finset α) {j : α} {s : Finset α}
    (hs : s ∈ event (forceClosure F) j) :
    K.erase j \ (s ∩ K) ∉ Up (K.erase j) (link (under K F) j) := by
  intro he
  obtain ⟨_, y, hy, hsub⟩ := mem_filter.mp he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hxK, hjx⟩ := mem_filter.mp hx
  obtain ⟨hxF, hxsub⟩ := mem_filter.mp hxK
  obtain ⟨hsU, hj⟩ := mem_filter.mp hs
  have hno := (subset_erase.mp (mem_powerset.mp hsU)).2
  have hd : s ⊆ xᶜ := by
    intro i hi
    refine mem_compl.mpr fun hxi => ?_
    have hr : i ∈ x.erase j := mem_erase.mpr ⟨fun e => hno (e ▸ hi), hxi⟩
    exact (mem_sdiff.mp (hsub hr)).2 (mem_inter.mpr ⟨hi, hxsub hxi⟩)
  have hn : j ∈ xᶜ := (mem_filter.mp hj).2 xᶜ (mem_image.mpr ⟨x, hxF, rfl⟩) hd
  exact mem_compl.mp hn hjx

/-- Project a fibre with prescribed exterior coordinates onto the block.
The projection preserves the sum and the upper-set property. -/
theorem force_slice (K : Finset α) {j : α} (hj : j ∈ K)
    {A : Finset (Finset α)} (ha : A ⊆ event (forceClosure F) j)
    (hu : upperOn (univ.erase j) A) (q : Finset α) :
    ∃ B : Finset (Finset α), B ⊆ (K.erase j).powerset ∧ upperOn (K.erase j) B ∧
      (∀ s ∈ B, K.erase j \ s ∉ Up (K.erase j) (link (under K F) j)) ∧
      (∑ s ∈ A with s \ K = q, score (bit K) s) =
        mass (K.erase j) B - (B.card : ℝ) := by
  let D := A.filter fun s => s \ K = q
  let B := D.image fun s => s ∩ K
  have hsU (s : Finset α) (hs : s ∈ D) : s ⊆ univ.erase j :=
    mem_powerset.mp (mem_filter.mp (ha (mem_filter.mp hs).1)).1
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (subset_erase.mpr ⟨inter_subset_right,
      fun he => (subset_erase.mp (hsU _ hs)).2 (mem_inter.mp he).1⟩)
  · intro z hz t ht hzt
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    have htK := mem_powerset.mp ht
    have htk := (subset_erase.mp htK).1
    have hm : s ∪ t ∈ A :=
      hu s (mem_filter.mp hs).1 _ (mem_powerset.mpr
        (union_subset (hsU _ hs) (htK.trans (erase_subset_erase j (subset_univ K)))))
        subset_union_left
    refine mem_image.mpr ⟨s ∪ t, mem_filter.mpr ⟨hm, ?_⟩, ?_⟩
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr htk, union_empty]
      exact (mem_filter.mp hs).2
    · rw [union_inter_distrib_right, inter_eq_left.mpr htk, union_eq_right.mpr hzt]
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact force_exclude K (ha (mem_filter.mp hs).1)
  · have hinj : Set.InjOn (fun s : Finset α => s ∩ K) ↑D := by
      intro s hs t ht hst
      change s ∩ K = t ∩ K at hst
      calc
        s = s \ K ∪ s ∩ K := (sdiff_union_inter _ _).symm
        _ = t \ K ∪ t ∩ K := by rw [(mem_filter.mp hs).2, (mem_filter.mp ht).2, hst]
        _ = t := sdiff_union_inter _ _
    have hcard : ((K.erase j).card : ℝ) + 1 = K.card := by
      exact_mod_cast card_erase_add_one hj
    have hb : (B.card : ℝ) = ∑ _ ∈ B, (1 : ℝ) := by simp
    rw [mass, hb, ← sum_sub_distrib]
    unfold B
    rw [sum_image hinj]
    refine sum_congr rfl fun s _ => ?_
    simp only [score, bit, sum_boole, filter_mem_eq_inter, univ_inter]
    linarith only [hcard]

/-- If a block has no thin link then its indicator passes every single-root test. -/
theorem force_tests (iso : ∀ (V : Finset α) (A : Finset (Finset α)),
    A ⊆ V.powerset → upperOn V A →
    3 * (A.card : ℝ) ≤ 2 * (2 : ℝ) ^ V.card → (A.card : ℝ) ≤ mass V A)
    (K : Finset α) (hK : ∀ j ∈ K, ¬tiny (K.erase j) (link (under K F) j)) :
    Tests (forceClosure F) (bit K) := by
  intro j A ha hu
  by_cases hj : j ∈ K
  · rw [← sum_fiberwise A (fun s => s \ K) (score (bit K))]
    refine sum_nonneg fun q _ => ?_
    obtain ⟨B, hb, hbU, hd, he⟩ := force_slice K hj ha hu q
    rw [he, sub_nonneg]
    apply iso _ B hb hbU
    have hsize := force_card hb (filter_subset _ _) hd
    have hlarge := not_lt.mp (hK j hj)
    unfold Up at hlarge
    linarith only [hsize, hlarge]
  · exact force_outside hj (ha.trans (filter_subset _ _)) hu

/-- A scarce union-closed family has a link of density less than one third
inside every nonempty block. -/
theorem peel_point (iso : ∀ (V : Finset α) (A : Finset (Finset α)),
    A ⊆ V.powerset → upperOn V A →
    3 * (A.card : ℝ) ≤ 2 * (2 : ℝ) ^ V.card → (A.card : ℝ) ≤ mass V A)
    (hu : UC F) (hr : Scarce F) : Thin F := by
  intro K hK
  by_contra hn
  have htests := force_tests (F := F) iso K (fun j hj h => hn ⟨j, hj, h⟩)
  have hnn : ∀ i, 0 ≤ bit K i := by
    intro i
    unfold bit
    split <;> norm_num
  have hcheck := (single_root_iff (force_closed F) hnn).mpr htests
  obtain ⟨hi, hs⟩ := force_stable hu _ rfl
  exact (force_positive hr hK).not_ge (hcheck _ hi hs)

end
end Trigger
