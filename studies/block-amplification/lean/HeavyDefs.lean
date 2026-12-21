import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option

namespace Amplify

open Finset

noncomputable section

/-- The positions hit by precisely one member of the chosen set. -/
def singles {I J : Type} [Fintype J] [DecidableEq J]
    (S : I → Finset J) (T : Finset I) : Finset J :=
  univ.filter fun j => (T.filter fun i => j ∈ S i).card = 1

/-- A common marker and, for each source, a private marker and m data positions. -/
abbrev Register (I : Type) (m : ℕ) := Option (I × Option (Fin m))

end
end Amplify
