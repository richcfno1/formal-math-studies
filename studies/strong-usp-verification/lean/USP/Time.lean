import USP.Reduction
import USP.IndexTime
import USP.Membership

namespace SUSP
open Family Mark Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section
variable {α : Type} {enc : α ↪ List Bool} {s i j k : α → ℕ}
  {ts : α → List Triple}

theorem fixed_rule (n : ℕ) (f : Family) (i j : ℕ) :
    fixedPart n f i j =
    match f with
    | X => if i = j then [1,2,2,1,0,2,1] else [2,2,1,1,2,2,2]
    | Y => [if i = j then 2 else 0, if i = j then 2 else 0,
         if i = (j+1)%n then 0 else 2, if i = (j+1)%n then 0 else 2, 0,
         if i = j then 1 else 0, 0]
    | Z => if i = j then [1,0,0,1,0,0,2] else [1,1,0,0,1,1,1] := by
  cases f <;> by_cases he : i = j <;> by_cases ht : i = (j+1)%n <;>
    simp only [fixedPart,fill,shift,Prod.mk.injEq] <;> simp [he,ht,slot,Cert.code] <;> split_ifs <;> decide

@[fun_prop]
theorem fixed_time (f : Family)
    (hs : ComputableInPolyTime s enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => fixedPart (s a) f (i a) (j a)) enc (encList encUnary) := by
  cases f <;> simp only [fixed_rule] <;> polytime

@[fun_prop]
theorem pair_time (f : Family) {b : α → Bool}
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => pairLetter f (i a) (j a) (k a) (b a)) enc encUnary := by
  cases f <;> simp only [pairLetter] <;> polytime

@[fun_prop]
theorem row_time (f : Family)
    (hs : ComputableInPolyTime s enc encUnary)
    (ht : ComputableInPolyTime ts enc encTriples)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => writeRow (dim (s a)) (rawEdge (s a) (ts a)) f (i a))
      enc (encList encUnary) := by
  polytime [writeRow]

theorem reduce_time (hs : ComputableInPolyTime s enc encUnary)
    (ht : ComputableInPolyTime ts enc encTriples) :
    ComputableInPolyTime (fun a => reduce (s a) (ts a)) enc Cert.encTable := by
  unfold Cert.encTable
  polytime [reduce, writeTable]
end

def compilePuzzle (I : ThreeDMInstance) : ℕ × Cert.Table :=
  reduce I.size (I.triples.map (fun t => (t.w,t.x,t.y)))

theorem compile_time : ComputableInPolyTime compilePuzzle encThreeDM Cert.encTable := by
  unfold compilePuzzle
  apply reduce_time
  · polytime
  · unfold encTriples
    polytime

end SUSP
