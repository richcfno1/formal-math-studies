import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BlockBound
open Finset
noncomputable section

def mean {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card Ω

def count {Ω A : Type} [Fintype Ω] [DecidableEq A] (f : Ω → A) (a : A) : ℕ :=
  (univ.filter fun x => f x = a).card

def info {Ω A : Type} [Fintype Ω] [DecidableEq A] (f : Ω → A) : ℝ :=
  mean fun x => Real.log (Fintype.card Ω) - Real.log (count f (f x))

def see {I A : Type} [DecidableEq I] (s : Finset I) (v : I → A) : I → Option A :=
  fun i => if i ∈ s then some (v i) else none

end
end BlockBound
