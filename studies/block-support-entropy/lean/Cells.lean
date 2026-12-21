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

theorem window_info (S : Ω → Finset I) (f : Ω → I → A)
    (op : Ω → Ω → Ω) (join : ∀ x y, S (op x y) = S x ∪ S y)
    (left : ∀ x y i, i ∉ S y → f (op x y) i = f x i)
    (right : ∀ x y i, i ∉ S x → f (op x y) i = f y i) (x y : Ω) :
    info (window S f x y) + info (window S f y x) ≤ Real.log (count S (S x ∪ S y)) := by
  let _ : Nonempty (Cell S x) := ⟨⟨x,rfl⟩⟩
  let _ : Nonempty (Cell S y) := ⟨⟨y,rfl⟩⟩
  have px : (0 : ℝ) < (univ.image (window S f x y)).card :=
    Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty))
  have py : (0 : ℝ) < (univ.image (window S f y x)).card :=
    Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty))
  apply (add_le_add (info_card _) (info_card _)).trans
  rw [← Real.log_mul px.ne' py.ne', ← Nat.cast_mul]
  exact Real.log_le_log (by rw [Nat.cast_mul]; exact mul_pos px py)
    (Nat.cast_le.mpr (window_size S f op join left right x y))

theorem window_self (S : Ω → Finset I) (f : Ω → I → A)
    (op : Ω → Ω → Ω)
    (left : ∀ x y i, i ∉ S y → f (op x y) i = f x i)
    (right : ∀ x y i, i ∉ S x → f (op x y) i = f y i) (x : Ω) :
    info (window S f x x) = 0 := by
  have e (u v : Cell S x) : window S f x x u = window S f x x v := by
    funext i
    by_cases h : i ∈ S x
    · simp [window, see, h]
    have a := left u.val v.val i (by rwa [v.property])
    have b := right u.val v.val i (by rwa [u.property])
    simp [window, see, h, a.symm.trans b]
  have z (u : Cell S x) : count (window S f x x) (window S f x x u) = Fintype.card (Cell S x) := by
    unfold count
    rw [filter_true_of_mem (by exact fun v _ => e v u), card_univ]
  simp [info, mean, z]

end
end BlockBound
