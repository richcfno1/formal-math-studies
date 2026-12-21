import Boxes

namespace StrictMajority

/-- Rows carrying one particular label. -/
def slice {I L : Type} [DecidableEq L] (F : Family I) (t : (I → Bool) → L) (l : L) : Family I :=
  F.filter fun x => t x = l

/-- Uniform independent input labels give a strict drop in the upper bound
on the logarithmic slice size. -/
def Decrease {I L : Type} [Fintype L] [SemilatticeSup L] [DecidableEq L]
    (F : Family I) (t : (I → Bool) → L) : Prop :=
  (∀ l, 0 < (slice F t l).card) ∧
  ∃ g : L → L → ℝ,
    (∀ a b l, a ≤ l → b ≤ l → sizeLog (slice F t l) ≤ g a b) ∧
    (∑ a, ∑ b, ((slice F t a).card : ℝ) * (slice F t b).card * g a b) <
      (F.card : ℝ) * ∑ a, ((slice F t a).card : ℝ) * sizeLog (slice F t a)

end StrictMajority
