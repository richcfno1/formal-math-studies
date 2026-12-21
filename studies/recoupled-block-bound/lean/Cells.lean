import Prices
import Info

namespace BlockBound
open Finset
noncomputable section

variable {Ω I A : Type} [Fintype Ω] [DecidableEq I] [Fintype I]
abbrev Cell (S : Ω → Finset I) (x : Ω) := {z : Ω // S z = S x}

omit [Fintype I] in
theorem cell_card (S : Ω → Finset I) (x : Ω) :
    Fintype.card (Cell S x) = count S (S x) := by
  exact Fintype.card_subtype _

def window (S : Ω → Finset I) (f : Ω → I → A) (x y : Ω)
    (z : Cell S x) := see (univ \ S y) (f z.val)

variable [DecidableEq A]

theorem window_size (S : Ω → Finset I) (f : Ω → I → A)
    (op : Ω → Ω → Ω) (join : ∀ x y, S (op x y) = S x ∪ S y)
    (left : ∀ x y i, i ∉ S y → f (op x y) i = f x i)
    (right : ∀ x y i, i ∉ S x → f (op x y) i = f y i) (x y : Ω) :
    (univ.image (window S f x y)).card * (univ.image (window S f y x)).card ≤
      count S (S x ∪ S y) := by
  let read := fun z => (see (univ \ S y) (f z), see (univ \ S x) (f z))
  have sub : univ.image (window S f x y) ×ˢ univ.image (window S f y x) ⊆
      (univ.filter fun z => S z = S x ∪ S y).image read := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    obtain ⟨v, _, rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨op u.val v.val, mem_filter.mpr
      ⟨mem_univ _, by rw [join, u.property, v.property]⟩, ?_⟩
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ S y
      · simp [read, see, hi, window]
      simp [read, see, hi, window, left u.val v.val i (by rwa [v.property])]
    · funext i
      by_cases hi : i ∈ S x
      · simp [read, see, hi, window]
      simp [read, see, hi, window, right u.val v.val i (by rwa [u.property])]
  rw [← card_product]
  exact (card_le_card sub).trans card_image_le

end
end BlockBound
