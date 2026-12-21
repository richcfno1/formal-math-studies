import Means
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace BlockBound
open Finset

noncomputable def rate {Ω A : Type} [Fintype Ω] [DecidableEq A]
    (f : Ω → A) (b : Ω → Bool) (x : Ω) : ℝ :=
  (count (fun y => (f y, b y)) (f x, true) : ℝ) / count f (f x)

noncomputable def beta : ℝ := Real.log 2 - Real.binEntropy (1/4)

end BlockBound
