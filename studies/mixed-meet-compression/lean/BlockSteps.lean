import Rect

/-! # Coordinate operations on disjoint blocks -/

namespace Orient
open Finset

variable {I J K : Type} [DecidableEq I] [DecidableEq K]

theorem expand_iff_insert (i : I) (F : Family I) (z : Finset I) :
    z ∈ expand i F ↔ z ∈ F ∨ (i ∉ z ∧ insert i z ∈ F) := by
  rw [mem_expand]
  constructor
  · rintro (hz | ⟨x,hx,rfl⟩)
    · exact Or.inl hz
    · by_cases hi : i ∈ x
      · exact Or.inr ⟨notMem_erase _ _,by rwa [insert_erase hi]⟩
      · exact Or.inl (by rwa [erase_eq_of_notMem hi])
  · rintro (hz | ⟨hi,hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_,hz,erase_insert hi⟩

theorem block_erase_left (x : Finset I) (y : Finset K) (i : I) :
    (x.disjSum y).erase (Sum.inl i) = (x.erase i).disjSum y := by
  ext (j | j) <;> simp [mem_erase]

theorem block_erase_right (x : Finset I) (y : Finset K) (k : K) :
    (x.disjSum y).erase (Sum.inr k) = x.disjSum (y.erase k) := by
  ext (j | j) <;> simp [mem_erase]

theorem block_insert_left (x : Finset I) (y : Finset K) (i : I) :
    insert (Sum.inl i) (x.disjSum y) = (insert i x).disjSum y := by
  ext (j | j) <;> simp [mem_insert]

theorem block_insert_right (x : Finset I) (y : Finset K) (k : K) :
    insert (Sum.inr k) (x.disjSum y) = x.disjSum (insert k y) := by
  ext (j | j) <;> simp [mem_insert]

theorem shift_rect_left (F : Family I) (G : Family K) (i : I) :
    shift (Sum.inl i) (rect F G) = rect (shift i F) G := by
  ext z
  rw [← toLeft_disjSum_toRight (u := z)]
  simp only [mem_shift,block_erase_left,block_insert_left,pair_mem,inl_mem_disjSum]
  tauto

theorem shift_rect_right (F : Family I) (G : Family K) (k : K) :
    shift (Sum.inr k) (rect F G) = rect F (shift k G) := by
  ext z
  rw [← toLeft_disjSum_toRight (u := z)]
  simp only [mem_shift,block_erase_right,block_insert_right,pair_mem,inr_mem_disjSum]
  tauto

theorem expand_rect_left (F : Family I) (G : Family K) (i : I) :
    expand (Sum.inl i) (rect F G) = rect (expand i F) G := by
  ext z
  rw [← toLeft_disjSum_toRight (u := z)]
  simp only [expand_iff_insert,block_insert_left,pair_mem,inl_mem_disjSum]
  tauto

theorem expand_rect_right (F : Family I) (G : Family K) (k : K) :
    expand (Sum.inr k) (rect F G) = rect F (expand k G) := by
  ext z
  rw [← toLeft_disjSum_toRight (u := z)]
  simp only [expand_iff_insert,block_insert_right,pair_mem,inr_mem_disjSum]
  tauto

theorem step_left (F : J → Family I) (G : J → Family K) (i : I) (A : J → Bool) :
    step (Sum.inl i) A (blocks F G) = blocks (step i A F) G := by
  funext j
  cases h : A j
  · simpa only [step,blocks,h,Bool.false_eq_true,ite_false] using
      expand_rect_left (F j) (G j) i
  · simpa only [step,blocks,h,ite_true] using shift_rect_left (F j) (G j) i

theorem step_right (F : J → Family I) (G : J → Family K) (k : K) (A : J → Bool) :
    step (Sum.inr k) A (blocks F G) = blocks F (step k A G) := by
  funext j
  cases h : A j
  · simpa only [step,blocks,h,Bool.false_eq_true,ite_false] using
      expand_rect_right (F j) (G j) k
  · simpa only [step,blocks,h,ite_true] using shift_rect_right (F j) (G j) k

end Orient
