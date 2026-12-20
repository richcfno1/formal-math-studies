import Compression
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod

namespace Orient
open Finset
variable {I K J : Type} [DecidableEq I] [DecidableEq K]

def rect (F : Family I) (G : Family K) : Family (I ⊕ K) :=
  (F ×ˢ G).image (fun t => t.1.disjSum t.2)

def blocks (F : J → Family I) (G : J → Family K) (j : J) :=
  rect (F j) (G j)

omit [DecidableEq I] [DecidableEq K] in
theorem disj_eq {x u : Finset I} {y v : Finset K} :
    x.disjSum y = u.disjSum v ↔ x = u ∧ y = v := by
  constructor
  · intro he
    constructor
    · ext i
      rw [← inl_mem_disjSum (t := y),he,inl_mem_disjSum]
    · ext k
      rw [← inr_mem_disjSum (s := x),he,inr_mem_disjSum]
  · rintro ⟨rfl,rfl⟩
    rfl

theorem rect_iff {F : Family I} {G : Family K} {z : Finset (I ⊕ K)} :
    z ∈ rect F G ↔ ∃ x ∈ F, ∃ y ∈ G, x.disjSum y = z := by
  simp [rect]
  exact ⟨fun ⟨x,y,⟨hx,hy⟩,e⟩ => ⟨x,hx,y,hy,e⟩,fun ⟨x,hx,y,hy,e⟩ => ⟨x,y,⟨hx,hy⟩,e⟩⟩

theorem pair_mem {F : Family I} {G : Family K} {x : Finset I} {y : Finset K} :
    x.disjSum y ∈ rect F G ↔ x ∈ F ∧ y ∈ G := by
  simp [rect_iff]

theorem rect_card (F : Family I) (G : Family K) :
    (rect F G).card = F.card * G.card := by
  rw [rect,card_image_of_injOn,card_product]
  intro x _ y _ he
  exact Prod.ext (disj_eq.mp he).1 (disj_eq.mp he).2

end Orient
