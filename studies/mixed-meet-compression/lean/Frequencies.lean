import Factor
import Example

namespace Orient
open Finset

variable {I K : Type} [DecidableEq I] [DecidableEq K]

def hits (F : Family I) (i : I) : ℕ :=
  (F.filter fun x => i ∈ x).card

theorem hits_left (F : Family I) (G : Family K) (i : I) :
    hits (rect F G) (Sum.inl i) = hits F i * G.card := by
  have he : (rect F G).filter (fun x => Sum.inl i ∈ x) =
      rect (F.filter fun x => i ∈ x) G := by
    ext z
    simp only [mem_filter, rect_components, mem_toLeft, and_assoc, and_left_comm, and_comm]
  rw [hits, he, rect_card, hits]

theorem hits_right (F : Family I) (G : Family K) (k : K) :
    hits (rect F G) (Sum.inr k) = F.card * hits G k := by
  have he : (rect F G).filter (fun x => Sum.inr k ∈ x) =
      rect F (G.filter fun x => k ∈ x) := by
    ext z
    simp only [mem_filter, rect_components, mem_toRight, and_assoc]
  rw [hits, he, rect_card, hits]

theorem example_hits (i : Fin 3) :
    hits (examplePair false) i + hits (examplePair true) i = 4 := by
  revert i
  decide

end Orient
