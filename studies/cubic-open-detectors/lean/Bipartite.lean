import Diameter

namespace Detect
namespace Graph

open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {side : V → Bool}
  {S : Finset V}

theorem complement (S : Finset V) : Sᶜ.card + S.card = Fintype.card V := by
  rw [card_compl]
  have := card_le_univ S
  omega

theorem one_each (c : G.Cubic) (l : G.Linear) (p : G.Bip side) (d : G.DiameterLE 5) :
    G.DET S ↔ Set.InjOn side ↑(Sᶜ : Finset V) := by
  constructor
  · intro det x a y b e
    exact det.sparse c (mem_compl.mp a) (mem_compl.mp b) ((diameter c p).mp d x y e)
  · intro h
    apply (characterization c).mpr
    exact ⟨l,fun _ _ a b e => h (mem_compl.mpr a) (mem_compl.mpr b) (e.same p)⟩

theorem big (c : G.Cubic) (l : G.Linear) (p : G.Bip side) (d : G.DiameterLE 5)
    (det : G.DET S) : Fintype.card V ≤ S.card+2 := by
  have h := (one_each c l p d).mp det
  have le := card_le_univ ((Sᶜ : Finset V).image side)
  rw [card_image_of_injOn h,Fintype.card_bool] at le
  have := complement S
  omega

theorem omit_two (c : G.Cubic) (l : G.Linear) (p : G.Bip side) {x y : V}
    (e : side x ≠ side y) : G.DET ({x,y} : Finset V)ᶜ := by
  refine (characterization c).mpr ⟨l,?_⟩
  intro a b m n h
  have eq := h.same p
  simp only [mem_compl,not_not,mem_insert,mem_singleton] at m n
  grind

theorem omit_three (c : G.Cubic) (l : G.Linear) (p : G.Bip side) {x y z : V}
    (e : side x=side y) (f : side x ≠ side z)
    (a : ¬G.Four x y) : G.DET ({x,y,z} : Finset V)ᶜ := by
  refine (characterization c).mpr ⟨l,?_⟩
  intro u v m n h
  have eq := h.same p
  have rev := h.flip
  simp only [mem_compl,not_not,mem_insert,mem_singleton] at m n
  grind

theorem extremal [Nonempty V] (c : G.Cubic) (l : G.Linear) (p : G.Bip side) :
    G.Minimum (Fintype.card V-2) ↔ G.DiameterLE 5 := by
  constructor
  · intro m
    apply (diameter c p).mpr
    intro x y eq
    by_contra bad
    obtain ⟨z,n⟩ := c.neighbor x
    have f := (p n).symm
    have xy : x ≠ y := by
      rintro rfl
      exact bad (.short (G.reverse n) (G.reverse n))
    have xz : x ≠ z := fun e => f (e ▸ rfl)
    have yz : y ≠ z := by grind
    have size : ({x,y,z} : Finset V).card=3 := by simp [xy,xz,yz]
    have h := m.2 _ (omit_three c l p eq f bad)
    rw [card_compl,size] at h
    have cap := card_le_univ ({x,y,z} : Finset V)
    omega
  · intro d
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨y,a⟩ := c.neighbor x
    refine ⟨⟨_,omit_two c l p (p a),?_⟩,?_⟩
    · have e : y ≠ x := by rintro rfl; exact G.simple _ a
      rw [card_compl,card_pair e]
    · intro S h
      have := big c l p d h
      omega

theorem optimal_iff (c : G.Cubic) (l : G.Linear) (p : G.Bip side) (d : G.DiameterLE 5) :
    G.DET S ∧ S.card+2=Fintype.card V ↔
      ∃ x y : V, side x ≠ side y ∧ S=({x,y} : Finset V)ᶜ := by
  constructor
  · rintro ⟨det,e⟩
    have h := complement S
    obtain ⟨x,y,ne,t⟩ := card_eq_two.mp (show Sᶜ.card=2 by omega)
    refine ⟨x,y,?_,by rw [← t,compl_compl]⟩
    have j := (one_each c l p d).mp det
    exact fun eq => ne (j (by simp [t]) (by simp [t]) eq)
  · rintro ⟨x,y,ne,rfl⟩
    have u : x ≠ y := fun h => ne (congrArg side h)
    exact ⟨omit_two c l p ne,by simpa [card_pair u] using complement ({x,y} : Finset V)⟩

end Graph
end Detect
