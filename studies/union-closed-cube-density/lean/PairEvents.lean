import PairSupport

/-! # Inserting a coordinate before testing for a row of the opposite slice -/

namespace Trigger

open Finset

variable {α : Type} [LinearOrder α] {V : Finset α} {B R : Finset (Finset α)}

/-- In the event for i we are free to add i to the test set. -/
def addEvent (V : Finset α) (R : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  V.powerset.filter fun y => ∃ x ∈ R, i ∈ x ∧ x ⊆ insert i y

def inside (V : Finset α) (B : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  (Up V B).filter fun y => moving V B y ⊆ A

theorem add_upper (V : Finset α) (R : Finset (Finset α)) (i : α) :
    upperOn V (addEvent V R i) := by
  intro y hy t ht hyt
  obtain ⟨x,hx,hi,hxy⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨ht,x,hx,hi,hxy.trans (insert_subset_insert i hyt)⟩

theorem inside_upper (hu : UC B) (V A : Finset α) : upperOn V (inside V B A) := by
  intro y hy t ht hyt
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨up_upper V B _ hy _ ht hyt,(moving_mono hu hy hyt).trans ha⟩

/-- Each witness in R supplies two test sets, with and without i. -/
theorem add_count (hr : R ⊆ V.powerset) (i : α) :
    2 * col R i ≤ ((addEvent V R i).card:ℝ) := by
  let T := R.filter fun x => i ∈ x
  let H := T.image fun x => x.erase i
  have he : H.card = T.card := by
    refine card_image_of_injOn fun x hx y hy h => ?_
    exact (insert_erase (mem_filter.mp hx).2).symm.trans
      ((congrArg (insert i) h).trans (insert_erase (mem_filter.mp hy).2))
  have hd : Disjoint T H := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact notMem_erase i y (mem_filter.mp hx).2
  have hsub : T ∪ H ⊆ addEvent V R i := by
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨hr',hi⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hr hr',y,hr',hi,subset_insert i y⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hr',hi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans
        (mem_powerset.mp (hr hr'))),x,hr',hi,(insert_erase hi).symm.subset⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,he,← two_mul] at h
  change 2 * (T.card:ℝ) ≤ _
  exact_mod_cast h

theorem residue_mem {y : Finset α} (hy : y ∈ Up V B) :
    y \ coreRow B y ∈ basin V B (coreRow B y) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans
    (mem_powerset.mp (mem_filter.mp hy).1)),?_,?_⟩
  · rw [union_sdiff_of_subset (core_sub B y)]
  · exact disjoint_left.mpr fun _ hi hz => (mem_sdiff.mp hz).2 hi

/-- A witness for i is incompatible with staying in the same basin after
adjoining i to the residue. -/
theorem add_forbidden (hu : UC B) (hs : ∀ x ∈ R, ∀ y ∈ B, x ∪ y ∈ B)
    {y : Finset α} {i : α} (hy : y ∈ Up V B) (ha : y ∈ addEvent V R i)
    (hi : i ∉ coreRow B y) : insert i (y \ coreRow B y) ∉ basin V B (coreRow B y) := by
  intro hz
  obtain ⟨x,hx,hix,hsub⟩ := (mem_filter.mp ha).2
  have hi' : i ∈ coreRow B (insert i y) :=
    sub_core (hs x hx _ (core_mem hu hy)) (union_subset hsub
      ((core_sub B y).trans (subset_insert _ _))) (mem_union_left _ hix)
  have he := (basin_eq hz).1
  rw [union_insert,union_sdiff_of_subset (core_sub B y)] at he
  exact hi (he ▸ hi')

/-- A nonempty residue would obstruct the event for one of its own
coordinates. With empty residue, every moving coordinate obstructs it. -/
theorem add_inter (hb : B ⊆ V.powerset) (hu : UC B)
    (hs : ∀ x ∈ R, ∀ y ∈ B, x ∪ y ∈ B) (i j : α) :
    (inside V B {i,j} ∩ addEvent V R i) ∩ addEvent V R j ⊆ lowSet V B 1 := by
  intro y hy
  obtain ⟨h, hj⟩ := mem_inter.mp hy
  obtain ⟨h, hi⟩ := mem_inter.mp h
  obtain ⟨hy,hm⟩ := mem_filter.mp h
  have hno (k : α) (hk : k ∈ moving V B y) :
      insert k (y \ coreRow B y) ∉ basin V B (coreRow B y) := by
    have ha : y ∈ addEvent V R k := by
      rcases mem_insert.mp (hm hk) with rfl|he
      · exact hi
      · rwa [mem_singleton.mp he]
    exact add_forbidden hu hs hy ha
      (disjoint_right.mp (basin_eq (moving_singleton hb hu hy hk)).2 (mem_singleton_self _))
  have hz : y \ coreRow B y = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    apply hno k (mem_biUnion.mpr ⟨_,residue_mem hy,hk⟩)
    rw [insert_eq_of_mem hk]
    exact residue_mem hy
  have he : moving V B y = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    apply hno k hk
    rw [hz]
    exact moving_singleton hb hu hy hk
  refine mem_filter.mpr ⟨hy,(moving_count V B y).trans ?_⟩
  simp [he]

/-- Two applications of Harris bound the product of the three counts. -/
theorem pair_triple (hb : B ⊆ V.powerset) (hu : UC B) (hr : R ⊆ V.powerset)
    (hs : ∀ x ∈ R, ∀ y ∈ B, x ∪ y ∈ B) (i j : α) :
    ((inside V B {i,j}).card:ℝ) * (2 * col R i) * (2 * col R j) ≤
      ((2:ℝ)^V.card)^2 * (lowSet V B 1).card := by
  let A := inside V B {i,j}
  let E := addEvent V R i
  let H := addEvent V R j
  have ha : A ⊆ V.powerset := (filter_subset _ _).trans (filter_subset _ _)
  have he : E ⊆ V.powerset := filter_subset _ _
  have hh : H ⊆ V.powerset := filter_subset _ _
  have hu' : upperOn V (A ∩ E) := by
    intro y hy t ht hyt
    obtain ⟨ha',he'⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨inside_upper hu V _ _ ha' _ ht hyt,add_upper V R i _ he' _ ht hyt⟩
  have h₁ := harris_cube ha he (inside_upper hu V _) (add_upper V R i)
  have h₂ := harris_cube (inter_subset_left.trans ha) hh hu' (add_upper V R j)
  have h₃ : (((A ∩ E) ∩ H).card:ℝ) ≤ (lowSet V B 1).card :=
    by exact_mod_cast card_le_card (add_inter hb hu hs i j)
  have h₄ := (mul_le_mul_of_nonneg_left (add_count hr i)
    (Nat.cast_nonneg (α:=ℝ) A.card)).trans h₁
  have hj : 0 ≤ 2 * col R j := by unfold col; positivity
  refine (mul_le_mul h₄ (add_count hr j) hj (by positivity)).trans ?_
  rw [mul_assoc,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by positivity)

end Trigger
