import Cells
import Charges

namespace BlockBound
open Finset
noncomputable section

variable {Ω I A : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq A]

def reveal (S : Ω → Finset I) (W : Ω → I → ℝ) (x y : Ω) : ℝ :=
  ∑ i, W x i * absent S y i

variable [Nonempty Ω]

theorem tag_average {D : Type} [DecidableEq D] (tag : Ω → D) (S : Ω → Finset I) (hs : Sparse S) (W : Ω → I → ℝ)
    (p : ∀ x i, 0 ≤ W x i)
    (e : ∀ x, (∑ i, W x i) = Real.log (count tag (tag x))) :
    mean (fun x => mean (fun y =>
      Real.log (Fintype.card Ω) - reveal S W x y - reveal S W y x)) ≤ info tag := by
  have lower (x) : Real.log (count tag (tag x)) / 2 ≤ mean (fun y => reveal S W x y) := by
    rw [← e x]
    exact mask_lower hs (W x) (p x)
  have low := mean_le lower
  have t : mean (fun x => Real.log (count tag (tag x)) / 2) =
      (mean fun x => Real.log (count tag (tag x))) / 2 := by
    simp only [mean, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [t] at low
  simp only [info, mean_minus, mean_const, mean_swap (reveal S W)]
  linarith

end
end BlockBound
