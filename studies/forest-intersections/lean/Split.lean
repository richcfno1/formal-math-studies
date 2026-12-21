import Model
import Scalar
import Bounds
import Basics

/-! # Splitting a forest at a root of maximal scale -/

namespace ForestMeet
open Finset

variable {ι : Type} [DecidableEq ι]

/-- A split into smaller models, separated by one bit, with the given
recurrences for the marginals and the entropy contributions. -/
def HasRootSplit (A : Model ι) : Prop :=
  ∃ (i : ι) (C D : Model ι),
      Valid C ∧ Valid D ∧ C.n < A.n ∧ D.n < A.n ∧
      C.rows ⊆ A.rows ∧ D.rows ⊆ A.rows ∧
      (∀ x ∈ C.rows, i ∉ x) ∧ (∀ x ∈ D.rows, i ∈ x) ∧
      (∀ j, (A.scale : ℝ) * A.p j = ((A.scale : ℝ) - 1) * C.p j + D.p j) ∧
      (∀ j, (A.scale : ℝ) * A.w j =
        ((A.scale : ℝ) - 1) * C.w j + D.w j + toll A.scale * chi i j)

/-- The root bit is present only in the newly adjoined row. -/
theorem split_rooted {A : Model ι} (ha : Valid A) {i : ι} (hi : i ∉ A.top) :
    HasRootSplit (rooted A i) := by
  have hn := n_pos ha
  have hn' : (A.n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨i, A, fixed (insert i A.top), ha, Valid.leaf _, Nat.lt_succ_self _, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · change 1 < A.n + 1
    omega
  · exact subset_insert _ _
  · exact singleton_subset_iff.mpr (mem_insert_self _ _)
  · exact fun _ hx hix => hi (rows_sub ha hx hix)
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact mem_insert_self _ _
  · intro j
    simp only [rooted, fixed, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      mul_div_cancel₀ _ hn']
  · intro j
    simp only [rooted, fixed, toll, massLog, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, mul_div_cancel₀ _ hn', add_zero]

theorem split_parallel_rows {A C : Model ι} (B : Model ι) (h : C.rows ⊆ A.rows) :
    (parallel C B).rows ⊆ (parallel A B).rows := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := parallel_row_iff.mp hz
  exact parallel_row_iff.mpr ⟨x, h hx, y, hy, rfl⟩

/-- A component split still applies after adjoining a disjoint forest of no
larger scale. The extra forest contributes equally to both branches. -/
theorem split_parallel {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (hd : Disjoint A.top B.top) (hmax : B.scale ≤ A.scale) (hs : HasRootSplit A) :
    HasRootSplit (parallel A B) := by
  obtain ⟨i, C, D, hc, he, hcN, heN, hcA, heA, h₀, h₁, hp, hw⟩ := hs
  have hCT : C.top ⊆ A.top := rows_sub ha (hcA (rows_top hc))
  have hDT : D.top ⊆ A.top := rows_sub ha (heA (rows_top he))
  have hi : i ∉ B.top := disjoint_left.mp hd (hDT (h₁ _ (rows_top he)))
  refine ⟨i, parallel C B, parallel D B,
    Valid.prod hc hb (hd.mono_left hCT), Valid.prod he hb (hd.mono_left hDT),
    Nat.mul_lt_mul_of_pos_right hcN (n_pos hb), Nat.mul_lt_mul_of_pos_right heN (n_pos hb),
    split_parallel_rows B hcA, split_parallel_rows B heA, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := parallel_row_iff.mp hz
    exact fun hiz => (mem_union.mp hiz).elim (h₀ _ hx) (fun hiy => hi (rows_sub hb hy hiy))
  · intro z hz
    obtain ⟨x, hx, y, _, rfl⟩ := parallel_row_iff.mp hz
    exact mem_union_left _ (h₁ _ hx)
  · intro j
    simp only [parallel, max_eq_left hmax]
    linarith only [hp j]
  · intro j
    simp only [parallel, max_eq_left hmax]
    linarith only [hw j]

theorem splitting {A : Model ι} (h : Valid A) (hM : 2 ≤ A.scale) :
    ∃ (i : ι) (C D : Model ι),
      Valid C ∧ Valid D ∧ C.n < A.n ∧ D.n < A.n ∧
      C.rows ⊆ A.rows ∧ D.rows ⊆ A.rows ∧
      (∀ x ∈ C.rows, i ∉ x) ∧ (∀ x ∈ D.rows, i ∈ x) ∧
      (∀ j, (A.scale : ℝ) * A.p j = ((A.scale : ℝ) - 1) * C.p j + D.p j) ∧
      (∀ j, (A.scale : ℝ) * A.w j =
        ((A.scale : ℝ) - 1) * C.w j + D.w j + toll A.scale * chi i j) := by
  change HasRootSplit A
  induction h with
  | leaf s =>
    change 2 ≤ 1 at hM
    omega
  | root ha hi _ => exact split_rooted ha hi
  | @prod A B ha hb hd ihA ihB =>
    change 2 ≤ max A.scale B.scale at hM
    rcases le_total B.scale A.scale with h₁ | h₂
    · rw [max_eq_left h₁] at hM
      exact split_parallel ha hb hd h₁ (ihA hM)
    · rw [max_eq_right h₂] at hM
      rw [parallel_swap]
      exact split_parallel hb ha hd.symm h₂ (ihB hM)

end ForestMeet
