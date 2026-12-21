import Rect
import MeetClosed
import Mathlib.Data.Fintype.Sum

namespace Orient
open Finset

variable {I K J : Type} [DecidableEq I] [DecidableEq K]

theorem rect_components {F : Family I} {G : Family K} {z : Finset (I ⊕ K)} :
    z ∈ rect F G ↔ z.toLeft ∈ F ∧ z.toRight ∈ G := by
  rw [rect_iff]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    simpa only [toLeft_disjSum,toRight_disjSum] using And.intro hx hy
  · rintro ⟨hx,hy⟩
    refine ⟨_,hx,_,hy,?_⟩
    ext p
    cases p <;> simp

theorem rect_closed {F : Family I} {G : Family K} (hf : Closed F) (hg : Closed G) :
    Closed (rect F G) := by
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := rect_iff.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := rect_iff.mp hy
  refine rect_iff.mpr ⟨_,hf a ha c hc,_,hg b hb d hd,?_⟩
  ext p
  cases p <;> simp

variable [Fintype I] [Fintype K]

theorem product_blocks (F : J → Family I) (G : J → Family K) :
    product (blocks F G) = rect (product F) (product G) := by
  ext z
  rw [Orient.mem_product, rect_components, Orient.mem_product, Orient.mem_product]
  constructor
  · rintro ⟨x,hx,he⟩
    have h (j : J) := rect_components.mp (hx j)
    refine ⟨⟨fun j => (x j).toLeft,fun j => (h j).1,?_⟩,
      ⟨fun j => (x j).toRight,fun j => (h j).2,?_⟩⟩
    · intro i
      simpa only [mem_toLeft] using he (Sum.inl i)
    · intro k
      simpa only [mem_toRight] using he (Sum.inr k)
  · rintro ⟨⟨x,hx,he⟩,⟨y,hy,hf⟩⟩
    refine ⟨fun j => (x j).disjSum (y j),fun j => pair_mem.mpr ⟨hx j,hy j⟩,?_⟩
    rintro (i | k)
    · simpa only [mem_toLeft,inl_mem_disjSum] using he i
    · simpa only [mem_toRight,inr_mem_disjSum] using hf k

theorem common_blocks (F : J → Family I) (G : J → Family K) :
    common (blocks F G) = rect (common F) (common G) := by
  ext z
  simp only [blocks,mem_common,rect_components,forall_and]

end Orient
