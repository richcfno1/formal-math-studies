import Price
import Wedge

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
local notation "N" => Fintype.card V

theorem incident (d : G.Adj x y) : 0 < G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨y,(mem_neighborFinset _ _ _).mpr d⟩

theorem separate (f : NoTriangle G) (d : G.Adj x y) :
    G.neighborFinset y ⊆ (G.neighborFinset x)ᶜ := by
  intro z hz
  exact mem_compl.mpr (fun h => f x y z d ((mem_neighborFinset _ _ _).mp hz)
    ((mem_neighborFinset _ _ _).mp h).symm)

theorem limits (f : NoTriangle G) (d : G.Adj x y) : G.degree x + G.degree y ≤ N := by
  have a := card_le_card (separate f d)
  rw [card_compl,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at a
  have t := incident d.symm
  omega

def Ceiling (G : SimpleGraph V) (s : ℕ) :=
  ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ s

theorem automatic (f : NoTriangle G) : Ceiling G N := fun _ _ d => limits f d

def Saturated (G : SimpleGraph V) (s : ℕ) :=
  ∀ x y, G.Adj x y → G.degree x + G.degree y = s

def Tight (G : SimpleGraph V) (s : ℕ) :=
  ∀ x y, G.Adj x y → Split s (G.degree x) (G.degree y)

theorem tightSat {s : ℕ} (h : Tight G s) : Saturated G s := fun x y p => (h x y p).total

theorem opposite (f : NoTriangle G) (s : Saturated G N) (d : G.Adj x y) :
    G.neighborFinset y = (G.neighborFinset x)ᶜ := by
  apply eq_of_subset_of_card_le (separate f d)
  rw [card_compl,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
  have := s x y d
  omega

theorem foundParts (f : NoTriangle G) (s : Saturated G N) (d : G.Adj x y) :
    CompleteParts G (G.neighborFinset x) := by
  have left (u : V) (p : u ∈ G.neighborFinset x) :
      G.neighborFinset u = (G.neighborFinset x)ᶜ :=
    opposite f s ((mem_neighborFinset _ _ _).mp p)
  have right (u : V) (p : u ∉ G.neighborFinset x) :
      G.neighborFinset u = G.neighborFinset x := by
    have a : u ∈ G.neighborFinset y := by rw [opposite f s d]; exact mem_compl.mpr p
    rw [opposite f s ((mem_neighborFinset _ _ _).mp a),opposite f s d,compl_compl]
  intro u v
  rw [←mem_neighborFinset]
  by_cases p : u ∈ G.neighborFinset x
  · simp [left u p,p]
  simp [right u p,p]

theorem rigidity (f : NoTriangle G) (t : Tight G N) (d : G.Adj x y) : Balanced G := by
  rcases t x y d with a|b
  · exact ⟨_,by rw [card_neighborFinset_eq_degree,a.1],foundParts f (tightSat t) d⟩
  exact ⟨_,by rw [card_neighborFinset_eq_degree,b.1],foundParts f (tightSat t) d.symm⟩

end
end Triple
