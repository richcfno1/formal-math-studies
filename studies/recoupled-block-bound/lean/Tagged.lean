import Weights

namespace BlockBound
open Finset
noncomputable section

variable {Ω I A D : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq A]
  [DecidableEq D]

/-- Allocate information inside one tag fiber. A constant coordinate receives
zero weight. Projection sizes may be bounded using the larger support fiber. -/
theorem tagged_weights (S : Ω → Finset I) (tag : Ω → D) (f : Ω → I → A)
    (inj : Function.Injective f) (refineS : ∀ x y, tag x = tag y → S x = S y)
    (x : Ω) : ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = Real.log (count tag (tag x)) ∧
      (∀ i, (∀ u, tag u = tag x → f u i = f x i) → w i = 0) ∧
      ∀ y, (∑ i, w i * absent S y i) ≤ Real.log (univ.image (window S f x y)).card := by
  let T := {u : Ω // tag u = tag x}
  let _ : Nonempty T := ⟨⟨x, rfl⟩⟩
  let g := fun u : T => f u.val
  have ig : Function.Injective g := fun _ _ h => Subtype.ext (inj h)
  have ct : Fintype.card T = count tag (tag x) := Fintype.card_subtype _
  obtain ⟨w, p, e, hw⟩ := charges g
  rw [info_injective g ig, ct] at e
  refine ⟨w, p, e, ?_, ?_⟩
  · intro i hi
    have h := hw {i}
    rw [sum_singleton] at h
    refine le_antisymm (h.trans ?_) (p i)
    rw [← charge_empty g]
    apply charge_mono
    intro u v _
    apply (charge_eq _ _ _).mpr
    intro j hj
    rw [mem_singleton.mp hj]
    exact (hi u.val u.property).trans (hi v.val v.property).symm
  · intro y
    rw [mask_eq]
    let read := fun u : T => see (univ \ S y) (g u)
    refine (hw _).trans ((info_card read).trans ?_)
    have sub : univ.image read ⊆ univ.image (window S f x y) := by
      intro a ha
      obtain ⟨u, _, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨⟨u.val, refineS _ _ u.property⟩, mem_univ _, rfl⟩
    exact Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty)))
      (Nat.cast_le.mpr (card_le_card sub))

/-- A tag can refine the support without changing the joint projection bound.
Only the coordinates allowed to vary within the tag need carry weight. -/
theorem tagged_reveals (S : Ω → Finset I) (tag : Ω → D) (C : Ω → Finset I)
    (f : Ω → I → A) (inj : Function.Injective f)
    (op : Ω → Ω → Ω) (join : ∀ x y, S (op x y) = S x ∪ S y)
    (left : ∀ x y i, i ∉ S y → f (op x y) i = f x i)
    (right : ∀ x y i, i ∉ S x → f (op x y) i = f y i)
    (refineS : ∀ x y, tag x = tag y → S x = S y)
    (vary : ∀ x y i, tag x = tag y → i ∉ C x → f x i = f y i) :
    ∃ W : Ω → I → ℝ, (∀ x i, 0 ≤ W x i) ∧
      (∀ x, (∑ i, W x i) = Real.log (count tag (tag x))) ∧
      (∀ x i, i ∉ C x → W x i = 0) ∧ (∀ x, reveal S W x x = 0) ∧
      ∀ x y, reveal S W x y + reveal S W y x ≤ Real.log (count S (S x ∪ S y)) := by
  choose W p e fixed bound using tagged_weights S tag f inj refineS
  refine ⟨W, p, e, fun x i hi => fixed x i fun u hu => (vary x u i hu.symm hi).symm, ?_, ?_⟩
  · intro x
    rw [reveal, mask_eq]
    apply sum_eq_zero
    intro i hi
    have h := (mem_sdiff.mp hi).2
    apply fixed x i
    intro u hu
    exact (left u x i h).symm.trans (right u x i (by rwa [refineS u x hu]))
  · intro x y
    let _ : Nonempty (Cell S x) := ⟨⟨x, rfl⟩⟩
    let _ : Nonempty (Cell S y) := ⟨⟨y, rfl⟩⟩
    have px : (0 : ℝ) < (univ.image (window S f x y)).card :=
      Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty))
    have py : (0 : ℝ) < (univ.image (window S f y x)).card :=
      Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty))
    refine (add_le_add (bound x y) (bound y x)).trans ?_
    rw [← Real.log_mul px.ne' py.ne', ← Nat.cast_mul]
    exact Real.log_le_log (by rw [Nat.cast_mul]; exact mul_pos px py)
      (Nat.cast_le.mpr (window_size S f op join left right x y))

end
end BlockBound
