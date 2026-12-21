import Cells
import Charges

namespace BlockBound
open Finset
noncomputable section

variable {Ω I A : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq A]

def reveal (S : Ω → Finset I) (W : Ω → I → ℝ) (x y : Ω) : ℝ :=
  ∑ i, W x i * absent S y i

theorem cell_weights (S : Ω → Finset I) (f : Ω → I → A) (inj : Function.Injective f)
    (x : Ω) : ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = Real.log (count S (S x)) ∧
      ∀ y, (∑ i, w i * absent S y i) ≤ info (window S f x y) := by
  let _ : Nonempty (Cell S x) := ⟨⟨x,rfl⟩⟩
  let g := fun u : Cell S x => f u.val
  have ig : Function.Injective g := fun _ _ h => Subtype.ext (inj h)
  obtain ⟨w,p,e,hw⟩ := charges g
  rw [info_injective g ig, cell_card] at e
  refine ⟨w,p,e,fun y => ?_⟩
  rw [mask_eq]
  exact hw _

theorem reveals (S : Ω → Finset I) (f : Ω → I → A) (inj : Function.Injective f)
    (op : Ω → Ω → Ω) (join : ∀ x y, S (op x y) = S x ∪ S y)
    (left : ∀ x y i, i ∉ S y → f (op x y) i = f x i)
    (right : ∀ x y i, i ∉ S x → f (op x y) i = f y i) :
    ∃ W : Ω → I → ℝ, (∀ x i, 0 ≤ W x i) ∧
      (∀ x, (∑ i, W x i) = Real.log (count S (S x))) ∧
      (∀ x, reveal S W x x = 0) ∧
      ∀ x y, reveal S W x y + reveal S W y x ≤ Real.log (count S (S x ∪ S y)) := by
  choose W p e h using cell_weights S f inj
  refine ⟨W,p,e,fun x => ?_,fun x y =>
    (add_le_add (h x y) (h y x)).trans (window_info S f op join left right x y)⟩
  apply le_antisymm ((h x x).trans (window_self S f op left right x).le)
  exact sum_nonneg fun i _ => mul_nonneg (p x i)
    (by unfold absent; split <;> norm_num)

variable [Nonempty Ω]

theorem reveal_avg (S : Ω → Finset I) (hs : Sparse S) (W : Ω → I → ℝ)
    (p : ∀ x i, 0 ≤ W x i)
    (e : ∀ x, (∑ i, W x i) = Real.log (count S (S x))) :
    mean (fun x => mean (fun y =>
      Real.log (Fintype.card Ω) - reveal S W x y - reveal S W y x)) ≤ info S := by
  have lower (x) : Real.log (count S (S x)) / 2 ≤ mean (fun y => reveal S W x y) := by
    rw [← e x]
    exact mask_lower hs (W x) (p x)
  have low := mean_le lower
  have t : mean (fun x => Real.log (count S (S x)) / 2) =
      (mean fun x => Real.log (count S (S x))) / 2 := by
    simp only [mean, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [t] at low
  simp only [info, mean_minus, mean_const, mean_swap (reveal S W)]
  linarith

end
end BlockBound
