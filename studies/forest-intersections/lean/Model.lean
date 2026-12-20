import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recursive construction of uniform families of rooted forest ideals -/

namespace ForestMeet
open Finset
noncomputable section

variable {ι : Type} [DecidableEq ι]

structure Model (ι : Type) where
  rows : Finset (Finset ι)
  top : Finset ι
  n : ℕ
  scale : ℕ
  p : ι → ℝ
  w : ι → ℝ

def bit (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 1 else 0

def chi (i j : ι) : ℝ := if j = i then 1 else 0

def fixed (s : Finset ι) : Model ι :=
  ⟨{s}, s, 1, 1, bit s, fun _ => 0⟩

def parallel (A B : Model ι) : Model ι :=
  ⟨A.rows.biUnion (fun x => B.rows.image (fun y => x ∪ y)), A.top ∪ B.top,
    A.n * B.n, max A.scale B.scale, fun j => A.p j + B.p j, fun j => A.w j + B.w j⟩

def rooted (A : Model ι) (i : ι) : Model ι :=
  ⟨insert (insert i A.top) A.rows, insert i A.top, A.n+1, A.n+1,
    fun j => (A.n * A.p j + bit (insert i A.top) j) / (A.n+1 : ℝ),
    fun j => (A.n * A.w j + ((A.n+1 : ℝ)*Real.log (A.n+1 : ℝ) -
      (A.n : ℝ)*Real.log A.n) * chi i j) / (A.n+1 : ℝ)⟩

inductive Valid : Model ι → Prop where
  | leaf (s : Finset ι) : Valid (fixed s)
  | prod {A B : Model ι} : Valid A → Valid B → Disjoint A.top B.top → Valid (parallel A B)
  | root {A : Model ι} {i : ι} : Valid A → i ∉ A.top → Valid (rooted A i)

end
end ForestMeet
