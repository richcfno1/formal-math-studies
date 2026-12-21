import Systems
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Products of families on disjoint coordinates -/

namespace Capped
open Finset

variable {I W : Type} [DecidableEq I] [DecidableEq W]

def tensor (A : Family I) (B : Family W) : Family (I ⊕ W) :=
  (A ×ˢ B).image fun p => p.1.disjSum p.2

omit [DecidableEq I] [DecidableEq W] in
theorem pack_inj : Function.Injective
    (fun p : Finset I × Finset W => p.1.disjSum p.2) := by
  intro x y h
  exact Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2

theorem tensor_card (A : Family I) (B : Family W) :
    (tensor A B).card = A.card * B.card := by
  rw [tensor,card_image_of_injective _ pack_inj,card_product]

theorem tensor_left (A : Family I) (B : Family W) (i : I) :
    deg (tensor A B) (Sum.inl i) = deg A i * B.card := by
  simp only [deg,tensor,filter_image,card_image_of_injective _ pack_inj,
    inl_mem_disjSum,filter_product_left (fun x => i ∈ x),card_product]

theorem tensor_right (A : Family I) (B : Family W) (i : W) :
    deg (tensor A B) (Sum.inr i) = A.card * deg B i := by
  simp only [deg,tensor,filter_image,card_image_of_injective _ pack_inj,
    inr_mem_disjSum,filter_product_right (fun x => i ∈ x),card_product]

theorem split_union (x y : Finset I) (u v : Finset W) :
    x.disjSum u ∪ y.disjSum v = (x ∪ y).disjSum (u ∪ v) := by
  ext p
  cases p <;> simp

omit [DecidableEq I] [DecidableEq W] in
theorem recombine (z : Finset (I ⊕ W)) : z.toLeft.disjSum z.toRight = z := by
  ext p
  cases p <;> simp

theorem mem_tensor (A : Family I) (B : Family W) (z : Finset (I ⊕ W)) :
    z ∈ tensor A B ↔ z.toLeft ∈ A ∧ z.toRight ∈ B := by
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
    simpa using mem_product.mp h
  · intro h
    exact mem_image.mpr ⟨(z.toLeft,z.toRight),mem_product.mpr h,recombine z⟩

theorem tensor_fiber (A C : Family I) (B D : Family W) (z : Finset (I ⊕ W)) :
    (((tensor A B) ×ˢ (tensor C D)).filter fun p => p.1 ∪ p.2 = z).card ≤
      (((A ×ˢ C).filter fun p => p.1 ∪ p.2 = z.toLeft).card * (B.card * D.card)) := by
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn
    (fun p => ((p.1.toLeft,p.2.toLeft),(p.1.toRight,p.2.toRight))) ?_ ?_
  · intro p hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := (mem_tensor _ _ _).mp hx
    obtain ⟨hc,hd⟩ := (mem_tensor _ _ _).mp hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,by rw [← hz]; ext; simp⟩,
      mem_product.mpr ⟨hb,hd⟩⟩
  · intro p _ q _ he
    simp only [Prod.mk.injEq] at he
    apply Prod.ext
    · simpa only [recombine] using congrArg₂ disjSum he.1.1 he.2.1
    · simpa only [recombine] using congrArg₂ disjSum he.1.2 he.2.2

variable [Fintype I]

def power (t : ℕ) (A : Family I) : Family (Fin t × I) :=
  box fun _ => A

theorem power_card (t : ℕ) (A : Family I) : (power t A).card = A.card^t := by
  simp [power,box_card]

theorem power_deg (t : ℕ) (A : Family I) (p : Fin t × I) :
    deg (power t A) p * A.card = deg A p.2 * A.card^t := by
  rw [← power_card]
  exact box_deg (fun _ => A) p.1 p.2

end Capped
