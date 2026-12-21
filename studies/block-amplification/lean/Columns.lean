import Scale
import Mathlib.Data.Finset.Max

namespace Amplify

open Finset
noncomputable section

variable {α B : Type} [DecidableEq α] [DecidableEq B]

def column (F : Finset (Finset α)) (a : α) := F.filter fun x => a ∈ x

def leaders [Fintype α] (F : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (univ.filter fun a => ∀ b, column F a ⊆ column F b → column F b ⊆ column F a).image
    (column F)

theorem leader_above [Fintype α] (F : Finset (Finset α)) (x : α) :
    ∃ c : ↥(leaders F), column F x ⊆ c.val := by
  let D := univ.filter fun y => column F x ⊆ column F y
  have hd : D.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_max_image D (fun y => (column F y).card) hd
  have hxi : column F x ⊆ column F i := (mem_filter.mp hi).2
  refine ⟨⟨column F i, mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩,hxi⟩
  intro y hiy
  have hy : y ∈ D := mem_filter.mpr ⟨mem_univ _, Subset.trans hxi hiy⟩
  exact (eq_of_subset_of_card_le hiy (hm y hy)).symm.subset

theorem leaders_rare [Fintype α] (F : Finset (Finset α)) (hs : Strict F) :
    ∃ g : α → ↥(leaders F), Rare F g := by
  choose g hg using leader_above F
  refine ⟨g,?_⟩
  intro c
  have hi : (F.filter fun x => c ∈ x.image g) ⊆ c.val := by
    intro x hx
    obtain ⟨hf,hy⟩ := mem_filter.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact hg a (mem_filter.mpr ⟨hf,ha⟩)
  have hc : 2*c.val.card < F.card := by
    obtain ⟨a,_,he⟩ := mem_image.mp c.property
    rw [← he]
    exact hs a
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hi)) hc

def mark (g : α → B) (x : Finset α) := x.disjSum (x.image g)

omit [DecidableEq α] in
theorem mark_inj (g : α → B) : Function.Injective (mark g) := by
  intro a b h
  ext i
  have := congrArg (fun x => Sum.inl i ∈ x) h
  simpa [mark] using this

theorem mark_closed (F : Finset (Finset α)) (g : α → B) (hc : UC F) :
    UC (F.image (mark g)) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨x ∪ y,hc x hx y hy,?_⟩
  ext i
  cases i <;> simp only [mark,image_union,mem_union,inl_mem_disjSum,inr_mem_disjSum]

def owner (g : α → B) : α ⊕ B → B := Sum.elim g id

theorem mark_above (F : Finset (Finset α)) (g : α → B) (i : α ⊕ B) :
    column (F.image (mark g)) i ⊆ column (F.image (mark g)) (.inr (owner g i)) := by
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  cases i with
  | inl i => exact inr_mem_disjSum.mpr (mem_image_of_mem g (inl_mem_disjSum.mp hi))
  | inr i => exact hi

theorem mark_rare (F : Finset (Finset α)) (g : α → B) (hr : Rare F g) :
    Strict (F.image (mark g)) := by
  intro i
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (mark_above F g i)))
  unfold column
  rw [filter_image,card_image_of_injective _ (mark_inj g),card_image_of_injective _ (mark_inj g)]
  simpa [mark] using hr (owner g i)

theorem mark_bound [Fintype α] [Fintype B] (F : Finset (Finset α)) (g : α → B) :
    (leaders (F.image (mark g))).card ≤ Fintype.card B := by
  let q := fun b => column (F.image (mark g)) (.inr b)
  have hi : leaders (F.image (mark g)) ⊆ univ.image q := by
    intro c hc
    obtain ⟨i,h,rfl⟩ := mem_image.mp hc
    have h₁ := mark_above F g i
    exact mem_image.mpr ⟨owner g i, mem_univ _, Subset.antisymm ((mem_filter.mp h).2 _ h₁) h₁⟩
  exact (card_le_card hi).trans (card_image_le.trans_eq (card_univ))

def Many (k L : ℕ) : Prop :=
  ∃ (V : Type) (fv : Fintype V) (dv : DecidableEq V) (F : Finset (Finset V)),
    (@leaders V dv fv F).card ≤ k ∧ @UC V dv F ∧ @Strict V dv F ∧ L ≤ F.card

theorem large_iff_many (k L : ℕ) : Large k L ↔ Many k L := by
  constructor
  · rintro ⟨α,B,fa,fb,da,db,A,g,hk,hc,hr,hl⟩
    refine ⟨α ⊕ B,inferInstance,inferInstance,A.image (mark g),
      (mark_bound A g).trans hk, mark_closed A g hc, mark_rare A g hr,?_⟩
    rwa [card_image_of_injective _ (mark_inj g)]
  · rintro ⟨V,fv,dv,F,hk,hc,hr,hl⟩
    obtain ⟨g,hg⟩ := leaders_rare F hr
    refine ⟨V,↥(leaders F),fv,inferInstance,dv,inferInstance,F,g,?_,hc,hg,hl⟩
    rwa [Fintype.card_coe]

end
end Amplify
