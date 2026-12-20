import USP.Index
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeDimensionalMatching

/-! Unary certificates for the size and the adjacency test of the linearization. -/

namespace SUSP

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def encTriples := encList (encProd encUnary (encProd encUnary encUnary))

@[fun_prop]
theorem dim_time {α : Type} {enc : α ↪ List Bool} {s : α → ℕ}
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => dim (s a)) enc encUnary := by
  polytime [dim]

@[fun_prop]
theorem rawEdge_time {α : Type} {enc : α ↪ List Bool} {s i j k : α → ℕ} {ts : α → List Triple}
    (hs : ComputableInPolyTime s enc encUnary)
    (ht : ComputableInPolyTime ts enc encTriples)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => rawEdge (s a) (ts a) (i a) (j a) (k a)) enc encBool := by
  unfold encTriples at ht
  polytime [rawEdge]

end SUSP
