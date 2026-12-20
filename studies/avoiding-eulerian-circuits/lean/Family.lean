import Schedule

namespace Avoid
namespace Lengths

/-- The four lengths in order are A,H,P,Q. -/
structure Range (C : Lengths) : Prop where
  wide : C.l 0 + 3 ≤ C.l 1
  odd : ∃ r, C.l 1 = 2*r+1
  first : C.l 1 ≤ C.l 2 + 1
  second : C.l 1 ≤ C.l 3
  ordered : C.l 2 ≤ C.l 3
  close : C.l 3 + 1 ≤ C.l 2 + C.l 0

variable {C : Lengths}

theorem ready (h : C.Range) : C.Ready := by
  obtain ⟨w,⟨r,hr⟩,f,s,le,cl⟩ := h
  have ha := C.ok 0
  intro d x y cut near
  have all : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases all d with rfl|rfl|rfl|rfl
  · refine ⟨1,2,3,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,?_,?_,?_⟩⟩ <;> omega
  · by_cases zero : x = 0
    · refine ⟨0,2,3,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,?_,?_,?_⟩⟩ <;> omega
    · refine ⟨3,0,2,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,?_,?_,?_⟩⟩ <;> omega
  · by_cases clear : x+C.l 0+2 ≤ y ∨ y+2 ≤ x+C.l 0
    · refine ⟨0,1,3,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,clear,?_,?_⟩⟩ <;> omega
    · refine ⟨1,0,3,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,?_,?_,?_⟩⟩ <;> omega
  · by_cases clear : x+C.l 0+2 ≤ y ∨ y+2 ≤ x+C.l 0
    · refine ⟨0,1,2,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,clear,?_,?_⟩⟩ <;> omega
    · refine ⟨1,0,2,⟨⟨by decide,by decide,by unfold size; omega⟩,cut,near,?_,?_,?_⟩⟩ <;> omega

theorem two_tours (h : C.Range) : Doubly C.graph C.size := enough (ready h)

end Lengths
end Avoid
