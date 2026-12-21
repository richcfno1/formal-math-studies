import Model

/-! # Rows and occurrence counts of a forest model -/

namespace ForestMeet

open Finset

variable {ι : Type} [DecidableEq ι]

/-- Membership in the disjoint product is witnessed by a row from each factor. -/
theorem parallel_row_iff {A B : Model ι} {s : Finset ι} :
    s ∈ (parallel A B).rows ↔ ∃ x ∈ A.rows, ∃ y ∈ B.rows, x ∪ y = s := by
  simp only [parallel, mem_biUnion, mem_image]

theorem rows_top {A : Model ι} (h : Valid A) : A.top ∈ A.rows := by
  induction h with
  | leaf s => exact mem_singleton_self s
  | @prod A B _ _ _ ha hb => exact parallel_row_iff.mpr ⟨A.top, ha, B.top, hb, rfl⟩
  | root => exact mem_insert_self _ _

theorem rows_sub {A : Model ι} (h : Valid A) {x : Finset ι} (hx : x ∈ A.rows) :
    x ⊆ A.top := by
  induction h generalizing x with
  | leaf s =>
    have he : x = s := mem_singleton.mp hx
    exact he.subset
  | prod _ _ _ ha hb =>
    obtain ⟨u, hu, v, hv, rfl⟩ := parallel_row_iff.mp hx
    exact union_subset_union (ha hu) (hb hv)
  | @root A i _ _ ha =>
    rcases mem_insert.mp hx with rfl | hx
    · exact Subset.rfl
    · exact (ha hx).trans (subset_insert i A.top)

/-- The two projections recover the factors of a row. -/
theorem recover_row_pair {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (hd : Disjoint A.top B.top) {x y : Finset ι} (hx : x ∈ A.rows) (hy : y ∈ B.rows) :
    (x ∪ y) ∩ A.top = x ∧ (x ∪ y) ∩ B.top = y := by
  have hxa := rows_sub ha hx
  have hyb := rows_sub hb hy
  have hxb := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hxa hd)
  have hya := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hyb hd.symm)
  simp only [union_inter_distrib_right, inter_eq_left.mpr hxa, inter_eq_left.mpr hyb,
    hxb, hya, union_empty, empty_union, and_self]

theorem parallel_rows_image (A B : Model ι) :
    (parallel A B).rows = (A.rows ×ˢ B.rows).image (fun t => t.1 ∪ t.2) := by
  ext s
  rw [parallel_row_iff, mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨x, (mem_product.mp hxy).1, y, (mem_product.mp hxy).2, rfl⟩

theorem parallel_rows_injective {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (hd : Disjoint A.top B.top) :
    Set.InjOn (fun t : Finset ι × Finset ι => t.1 ∪ t.2) ↑(A.rows ×ˢ B.rows) := by
  rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv he
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  obtain ⟨h1, h2⟩ := recover_row_pair ha hb hd hx hy
  obtain ⟨h3, h4⟩ := recover_row_pair ha hb hd hu hv
  change x ∪ y = u ∪ v at he
  exact Prod.ext (h1.symm.trans ((congrArg (· ∩ A.top) he).trans h3))
    (h2.symm.trans ((congrArg (· ∩ B.top) he).trans h4))

theorem new_root_row {A : Model ι} (ha : Valid A) {i : ι} (hi : i ∉ A.top) :
    insert i A.top ∉ A.rows :=
  fun h => hi (rows_sub ha h (mem_insert_self i A.top))

theorem card_rows {A : Model ι} (h : Valid A) : A.rows.card = A.n := by
  induction h with
  | leaf s => exact card_singleton s
  | @prod A B ha hb hd ia ib =>
    rw [parallel_rows_image, card_image_of_injOn (parallel_rows_injective ha hb hd),
      card_product, ia, ib]
    rfl
  | @root A i ha hi ia =>
    change (insert (insert i A.top) A.rows).card = A.n + 1
    rw [card_insert_of_notMem (new_root_row ha hi), ia]

/-- Each column belongs to at most one of the two components. -/
theorem row_bit_sum {x y : Finset ι} (h : Disjoint x y) (j : ι) :
    bit (x ∪ y) j = bit x j + bit y j := by
  by_cases hx : j ∈ x
  · simp [bit, hx, disjoint_left.mp h hx]
  · simp [bit, hx]

theorem sum_parallel_bit {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (hd : Disjoint A.top B.top) (j : ι) :
    (∑ s ∈ (parallel A B).rows, bit s j) =
      (B.n : ℝ) * (∑ x ∈ A.rows, bit x j) + (A.n : ℝ) * (∑ y ∈ B.rows, bit y j) := by
  rw [parallel_rows_image, sum_image (parallel_rows_injective ha hb hd), sum_product]
  calc
    _ = ∑ x ∈ A.rows, ∑ y ∈ B.rows, (bit x j + bit y j) := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      exact row_bit_sum (disjoint_of_subset_right (rows_sub hb hy)
        (disjoint_of_subset_left (rows_sub ha hx) hd)) j
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_rows ha, card_rows hb]
      rw [← mul_sum]

theorem freq {A : Model ι} (h : Valid A) (j : ι) :
    (A.n : ℝ) * A.p j = ∑ x ∈ A.rows, bit x j := by
  induction h with
  | leaf s => simp [fixed]
  | prod ha hb hd ia ib =>
    rw [sum_parallel_bit ha hb hd j, ← ia, ← ib]
    simp only [parallel, Nat.cast_mul]
    ring
  | @root A i ha hi ia =>
    simp only [rooted, Nat.cast_add, Nat.cast_one, sum_insert (new_root_row ha hi)]
    rw [mul_div_cancel₀ _ (by positivity), ia, add_comm]

theorem meets {A : Model ι} (h : Valid A) {x y : Finset ι}
    (hx : x ∈ A.rows) (hy : y ∈ A.rows) : x ∩ y ∈ A.rows := by
  induction h generalizing x y with
  | leaf s =>
    have he : x = s := mem_singleton.mp hx
    have he' : y = s := mem_singleton.mp hy
    simp [fixed, he, he']
  | prod ha hb hd ia ib =>
    obtain ⟨u, hu, v, hv, rfl⟩ := parallel_row_iff.mp hx
    obtain ⟨w, hw, t, ht, rfl⟩ := parallel_row_iff.mp hy
    have hut := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_right (rows_sub hb ht)
      (disjoint_of_subset_left (rows_sub ha hu) hd))
    have hvw := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_right (rows_sub ha hw)
      (disjoint_of_subset_left (rows_sub hb hv) hd.symm))
    refine parallel_row_iff.mpr ⟨u ∩ w, ia hu hw, v ∩ t, ib hv ht, ?_⟩
    rw [union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left,
      hut, hvw, union_empty, empty_union]
  | @root A i ha _ ia =>
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · rw [inter_self]
      exact mem_insert_self _ _
    · rw [inter_eq_right.mpr ((rows_sub ha hy).trans (subset_insert i A.top))]
      exact mem_insert_of_mem hy
    · rw [inter_eq_left.mpr ((rows_sub ha hx).trans (subset_insert i A.top))]
      exact mem_insert_of_mem hx
    · exact mem_insert_of_mem (ia hx hy)

end ForestMeet
