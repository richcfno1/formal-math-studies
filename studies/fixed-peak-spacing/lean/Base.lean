import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
open MeasureTheory
namespace Peak
open scoped Classical
noncomputable section

def K (d : ℕ) (x y : ℝ) : ℝ :=
  ((x+y)^(d-1) - |x-y|^(d-1)) / (2*((d-1).factorial : ℝ))

def chain : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | [d], x, y => K d x y
  | d::e::t, x, y => ∫ z in (0:ℝ)..1, K d x z * chain (e::t) z y

def vol : ℕ → (List ℝ → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => ∫ x in (0:ℝ)..1, vol n (fun l => F (x::l))

def marks : List ℕ → List Bool
  | [] => []
  | [d] => List.replicate (d-1) false
  | d::e::t => List.replicate (d-1) false ++ true :: marks (e::t)

def peaks {α : Type} [LT α] [DecidableLT α] : α → List α → α → List Bool
  | _, [], _ => []
  | x, [u], y => decide (x < u ∧ y < u) :: []
  | x, u::v::t, y => decide (x < u ∧ v < u) :: peaks u (v::t) y

def noTies : ℝ → List ℝ → ℝ → Prop
  | x, [], y => x ≠ y
  | x, u::t, y => x ≠ u ∧ noTies u t y

def indicator (p : List Bool) (x y : ℝ) (l : List ℝ) : ℝ :=
  if noTies x l y ∧ peaks x l y = p then 1 else 0

def profile (D : List ℕ) : Prop := D ≠ [] ∧ ∀ d ∈ D, 2 ≤ d

def patternOf {n : ℕ} (π : Equiv.Perm (Fin n)) :=
  peaks n (List.ofFn fun i => (π i).val) n

def count (n : ℕ) (p : List Bool) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => patternOf π = p).card

end
end Peak
