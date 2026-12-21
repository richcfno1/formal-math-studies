import Compression
import MeetClosed
import Mathlib.Data.Finset.Prod

/-! # A strict inequality after a full schedule on three coordinates -/

namespace Orient
open Finset

def examplePair : Bool → Family (Fin 3)
  | false => {{1}, {1,2}, {0,1,2}}
  | true => {{0}, {0,2}, {0,1,2}}

theorem example_closed : ∀ j, Closed (examplePair j) := by
  unfold Closed
  decide

theorem example_card : ∀ j, (examplePair j).card = 3 := by
  decide

theorem product_bool {I : Type} [Fintype I] [DecidableEq I] (F : Bool → Family I) :
    product F = ((F false) ×ˢ (F true)).image (fun p => p.1 ∩ p.2) := by
  ext z
  rw [Orient.mem_product, mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨(x false,x true), Finset.mem_product.mpr ⟨hx _,hx _⟩, ?_⟩
    ext i
    simp [he i]
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    refine ⟨(fun j => if j then y else x), ?_, ?_⟩
    · intro j
      cases j
      · exact hx
      · exact hy
    · intro i
      simp

theorem common_bool {I : Type} [Fintype I] [DecidableEq I] (F : Bool → Family I) :
    common F = F false ∩ F true := by
  ext z
  simp [mem_common]

theorem example_product_rows :
    product examplePair = {∅, {0}, {1}, {2}, {0,2}, {1,2}, {0,1,2}} := by
  rw [product_bool]
  decide

theorem example_product : (product examplePair).card = 7 := by
  rw [example_product_rows]
  decide

def exampleSchedule : Schedule (Fin 3) Bool :=
  [(2,Bool.not),(1,id),(0,Bool.not)]

theorem example_common_rows :
    common (run examplePair exampleSchedule) = {∅, {0}, {1}, {2}, {0,1}, {1,2}} := by
  rw [common_bool]
  decide

theorem example_attain :
    ∃ s : Schedule (Fin 3) Bool, valid s ∧ s.length = 3 ∧
      (∀ i, ∃ t ∈ s, t.1 = i) ∧ (common (run examplePair s)).card = 6 := by
  refine ⟨exampleSchedule, ?_, rfl, ?_, ?_⟩
  · simp [valid, exampleSchedule]
  · simp [exampleSchedule]
    decide
  · rw [example_common_rows]
    decide

end Orient
