import Basics
import Bounds
import Weights

/-! # Conditioning a forest model on the presence of a point -/

namespace ForestMeet

open Finset

variable {ι : Type} [DecidableEq ι]

/-- A conditional model keeps the same top and uses the rows containing the
point. Its frequencies increase, while unnormalized weights decrease. -/
def Selection (A : Model ι) (i : ι) : Prop :=
  ∃ B : Model ι, Valid B ∧ B.top = A.top ∧ B.rows ⊆ A.rows ∧
    (∀ x ∈ B.rows, i ∈ x) ∧ B.n ≤ A.n ∧ (B.n : ℝ) = A.n * A.p i ∧
    (∀ j, A.p j ≤ B.p j) ∧ (∀ j, (B.n : ℝ) * B.w j ≤ A.n * A.w j)

/-- Conditioning the first factor of a product leaves the second unchanged. -/
theorem select_left {A B : Model ι} (hb : Valid B) (hd : Disjoint A.top B.top)
    {i : ι} (hi : i ∈ A.top) (h : Selection A i) : Selection (parallel A B) i := by
  obtain ⟨C, hc, ht, hs, hall, hn, he, hp, hw⟩ := h
  have hd' : Disjoint C.top B.top := ht.symm ▸ hd
  refine ⟨parallel C B, Valid.prod hc hb hd', ?_, ?_, ?_, Nat.mul_le_mul_right _ hn,
    ?_, ?_, ?_⟩
  · change C.top ∪ B.top = A.top ∪ B.top
    rw [ht]
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := parallel_row_iff.mp hx
    exact parallel_row_iff.mpr ⟨u, hs hu, v, hv, rfl⟩
  · intro x hx
    obtain ⟨u, hu, v, _, rfl⟩ := parallel_row_iff.mp hx
    exact mem_union_left v (hall u hu)
  · simp only [parallel, Nat.cast_mul, he, p_off hb (disjoint_left.mp hd hi)]
    ring
  · intro j
    exact add_le_add_left (hp j) _
  · intro j
    have hn' : (C.n : ℝ) ≤ A.n := by exact_mod_cast hn
    have hu := add_le_add (hw j) (mul_le_mul_of_nonneg_right hn' (w_nonneg hb j))
    have hv := mul_le_mul_of_nonneg_right hu (real_pos hb).le
    simp only [parallel, Nat.cast_mul]
    nlinarith only [hv]

/-- If a smaller model has higher frequencies and the same top, this
comparison persists when the two models receive the same new root. -/
theorem root_frequency_compare {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (ht : B.top = A.top) (hn : B.n ≤ A.n) (hp : ∀ j, A.p j ≤ B.p j)
    (k j : ι) : (rooted A k).p j ≤ (rooted B k).p j := by
  have ha' : 0 < (A.n : ℝ) + 1 := by positivity
  have hb' : 0 < (B.n : ℝ) + 1 := by positivity
  have hu : A.p j ≤ (rooted A k).p j := by
    apply (mul_le_mul_iff_right₀ ha').mp
    rw [root_p, add_mul, one_mul]
    have ht' : bit A.top j ≤ bit (insert k A.top) j := by
      by_cases hj : j ∈ A.top
      · simp [bit, hj]
      · simp [bit, hj]
        split <;> norm_num
    exact add_le_add_right ((p_top ha j).trans ht') _
  have hn' : (B.n : ℝ) ≤ A.n := by exact_mod_cast hn
  have hdrop := mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hu)
  have hraise := mul_le_mul_of_nonneg_left (hp j) (real_pos hb).le
  apply (mul_le_mul_iff_right₀ hb').mp
  rw [root_p, ht]
  nlinarith only [hdrop, hraise, root_p A k j]

/-- Conditioning on the root retains exactly the top row. -/
theorem select_new_root {A : Model ι} (ha : Valid A) {k : ι} (hk : k ∉ A.top) :
    Selection (rooted A k) k := by
  have h := Valid.root ha hk
  refine ⟨fixed (insert k A.top), Valid.leaf _, rfl, ?_, ?_, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro x hx
    have he : x = insert k A.top := mem_singleton.mp hx
    rw [he]
    exact mem_insert_self _ _
  · intro x hx
    have he : x = insert k A.top := mem_singleton.mp hx
    rw [he]
    exact mem_insert_self _ _
  · change ((1 : ℕ) : ℝ) = ↑(A.n + 1) * (rooted A k).p k
    rw [Nat.cast_add, Nat.cast_one, root_p, p_off ha hk]
    simp [bit]
  · exact p_top h
  · intro j
    change ((1 : ℕ) : ℝ) * 0 ≤ ((rooted A k).n : ℝ) * (rooted A k).w j
    rw [mul_zero]
    exact mul_nonneg (real_pos h).le (w_nonneg h j)

/-- When the chosen point lies below a new root, condition the old model
and then adjoin that same root to it. -/
theorem select_under_root {A : Model ι} (ha : Valid A) {k : ι} (hk : k ∉ A.top)
    {i : ι} (hi : i ∈ A.top) (h : Selection A i) : Selection (rooted A k) i := by
  obtain ⟨B, hb, ht, hs, hall, hn, he, hp, hw⟩ := h
  have hk' : k ∉ B.top := ht.symm ▸ hk
  refine ⟨rooted B k, Valid.root hb hk', ?_, ?_, ?_, Nat.add_le_add_right hn 1,
    ?_, root_frequency_compare ha hb ht hn hp k, ?_⟩
  · change insert k B.top = insert k A.top
    rw [ht]
  · change insert (insert k B.top) B.rows ⊆ insert (insert k A.top) A.rows
    rw [ht]
    exact insert_subset_insert _ hs
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_of_mem (ht.symm ▸ hi)
    · exact hall x hx
  · change ↑(B.n + 1) = ↑(A.n + 1) * (rooted A k).p i
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, root_p, he]
    simp [bit, hi]
  · intro j
    change ↑(B.n + 1) * (rooted B k).w j ≤ ↑(A.n + 1) * (rooted A k).w j
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, root_w, root_w]
    have hn' : (B.n : ℝ) ≤ A.n := by exact_mod_cast hn
    have hc : 0 ≤ chi k j := by
      unfold chi
      split <;> norm_num
    exact add_le_add (hw j)
      (mul_le_mul_of_nonneg_right (toll_mono (real_two hb) (add_le_add_left hn' 1)) hc)

theorem select_row {A : Model ι} (h : Valid A) {i : ι} (hi : i ∈ A.top) :
    ∃ B : Model ι, Valid B ∧ B.top = A.top ∧ B.rows ⊆ A.rows ∧
      (∀ x ∈ B.rows, i ∈ x) ∧ B.n ≤ A.n ∧ (B.n : ℝ) = A.n * A.p i ∧
      (∀ j, A.p j ≤ B.p j) ∧ (∀ j, (B.n : ℝ) * B.w j ≤ A.n * A.w j) := by
  change Selection A i
  induction h with
  | leaf s =>
    refine ⟨fixed s, Valid.leaf _, rfl, Subset.rfl, ?_, le_rfl, ?_, fun _ => le_rfl,
      fun _ => le_rfl⟩
    · intro x hx
      have he : x = s := mem_singleton.mp hx
      rw [he]
      exact hi
    · change i ∈ s at hi
      simp [fixed, bit, hi]
  | @prod A B ha hb hd ia ib =>
    rcases mem_union.mp hi with hx | hy
    · exact select_left hb hd hx (ia hx)
    · rw [parallel_swap]
      exact select_left ha hd.symm hy (ib hy)
  | @root A k ha hk ia =>
    rcases mem_insert.mp hi with rfl | hx
    · exact select_new_root ha hk
    · exact select_under_root ha hk hx (ia hx)

end ForestMeet
