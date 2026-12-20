import Source
import Caps

/-! A 17-vertex counterexample with the two contacts disjoint from
every nonterminal square. -/
namespace Squares
namespace Example

abbrev arm := ((start false).step true).step false
abbrev graph := arm.cap false

abbrev v (i : Fin 7) : graph.V := .inl (.inl (.inl i))
abbrev w (i : Fin 3) : graph.V := .inl (.inl (.inr i))
abbrev z (i : Fin 3) : graph.V := .inl (.inr i)
abbrev t (i : Fin 4) : graph.V := .inr i

def parts : Pieces graph 1 where
  left := ![z 1,t 0,t 1,t 2,t 3]
  right := ![v 0,v 4,v 1,v 5,v 6]
  q := ![![w 0,z 0,z 1,z 2], ![v 3,w 0,w 1,w 2], ![v 3,v 0,v 1,v 2]]

theorem proper : Separated parts := by
  constructor <;> unfold Apart <;> decide

set_option synthInstance.maxSize 4096 in
theorem pieces : Described parts := by
  constructor
  · unfold Function.Injective; decide
  · unfold Function.Injective; decide
  · unfold Function.Injective; decide
  · unfold Apart; decide
  · unfold Joint; decide
  · unfold Apart; decide
  · exact ⟨2,0,by decide⟩
  · exact ⟨1,2,0,2,by unfold four; decide,by unfold bic; decide,by decide⟩
  · decide
  · unfold HasEdge bic four
    decide +kernel

def coloring : graph.V → Bool
  | .inl (.inl (.inl i)) => ![false,true,false,true,false,true,true] i
  | .inl (.inl (.inr i)) => ![false,true,false] i
  | .inl (.inr i) => ![true,false,true] i
  | .inr i => ![false,true,true,true] i

theorem bipartite : graph.Bipartite := ⟨coloring,by decide⟩

theorem size : Fintype.card graph.V = 17 := by
  change Fintype.card ((strip false [false,true]).cap false).V = _
  rw [Mark.cap_size,strip_size]
  rfl

theorem outside : ¬Line graph := obstruction false false [false,true]

theorem nonminimal : ¬Forbidden graph := bent false false [false,true] (by simp [Straight])

end Example
open Example

theorem restricted_false : ¬Restricted :=
  fun h => nonminimal (h graph 1 parts pieces proper bipartite)

theorem counterexample : ¬Conjecture :=
  fun h => nonminimal (h graph 1 parts pieces)

end Squares
