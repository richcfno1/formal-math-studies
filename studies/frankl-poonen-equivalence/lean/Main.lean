import Equality
import Consequences
import Projection

/-!
# The union-closed sets conjecture and the strict-majority conjecture

The main equivalence is unconditional. Neither side is proved here.
-/

namespace StrictMajority
open Finset

theorem Bound.balanced (h : Bound 1 2) : Balanced := by
  intro I _ _ F hc hh i hi
  refine (hh i).eq_or_lt.resolve_right ?_
  intro hlt
  obtain ⟨x,hx,hxi⟩ := (positive_iff _ _).mp hi
  obtain ⟨j,hj⟩ := h.projection F (fun y => y i) hc ⟨x,hx,i,hxi⟩
    (fun _ _ => rfl) (single_decrease F i hi hlt)
  exact hj.not_ge (hh j)

theorem Bound.pairLower (h : Bound 1 2) : PairLower := by
  intro I _ _ F hc hh hb i j hi hj
  by_contra! hlt
  obtain ⟨x,hx,hxi⟩ := (positive_iff _ _).mp hi
  obtain ⟨y,hy,hyj⟩ := (positive_iff _ _).mp hj
  have hp : 0 < freq (F.filter fun x => x i = true) j :=
    (positive_iff _ _).mpr ⟨join x y,mem_filter.mpr ⟨hc x hx y hy,by simp [join,hxi]⟩,
      by simp [join,hyj]⟩
  obtain ⟨k,hk⟩ := h.projection F (fun z => (z i,z j)) hc ⟨x,hx,i,hxi⟩
    (fun _ _ => rfl) (pair_decrease F i j (hb i hi) (hb j hj) hp hlt)
  exact hk.not_ge (hh k)

/-- In a nonempty family with no strict majority, Frankl's conjecture
implies that arbitrary unions of the equivalence classes of used columns
give exactly the rows. -/
theorem Bound.patterns (h : Bound 1 2) {I : Type} [Fintype I] [DecidableEq I]
    (F : Family I) (hne : F.Nonempty)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hh : ∀ i, 2 * freq F i ≤ F.card) :
    ∀ x, Pattern F x ↔ x ∈ F :=
  equality_patterns h.balanced h.pairLower F hne hc hh

/-- Frankl's conjecture is equivalent to Poonen's strict-majority statement. -/
theorem frankl_iff_poonen : Bound 1 2 ↔ Poonen :=
  ⟨fun h => poonen_of_pair h.balanced h.pairLower, Poonen.bound⟩

end StrictMajority
