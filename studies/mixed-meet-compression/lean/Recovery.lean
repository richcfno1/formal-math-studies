import Compression
import MeetClosed
import Stability

/-! # The inverse on compressed output rows -/

namespace Orient
open Finset
variable {I J : Type} [DecidableEq I]

def traceRow (H : Family I) (x : Finset I) (s : Schedule I J) : Finset I :=
  match s with
  | [] => x
  | t :: tail => traceRow (shift t.1 H) (lower t.1 H x) tail

theorem trace_mem {H : Family I} {x : Finset I} (hx : x ∈ H) (s : Schedule I J) :
    traceRow H x s ∈ compress H s := by
  induction s generalizing H x with
  | nil => exact hx
  | cons t s ih =>
    exact ih (H := shift t.1 H) (x := lower t.1 H x) (mem_image_of_mem _ hx)

theorem trace_surj {H : Family I} {x : Finset I} (s : Schedule I J)
    (hx : x ∈ compress H s) : ∃ z ∈ H, traceRow H z s = x := by
  induction s generalizing H with
  | nil => exact ⟨x,hx,rfl⟩
  | cons t s ih =>
    obtain ⟨y,hy,e⟩ := ih (H := shift t.1 H) hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact ⟨z,hz,e⟩

theorem trace_iff {D H : Family I} (st : Stable D H) {x z : Finset I}
    (hx : x ∈ H) (hz : z ∈ D) (s : Schedule I J) :
    traceRow H x s ⊆ z ↔ x ⊆ z := by
  induction s generalizing H x with
  | nil => exact Iff.rfl
  | cons t s ih =>
    exact (ih (st.shift t.1) (mem_image_of_mem _ hx)).trans (st.lower_iff t.1 hx hz)

/-- Least original row above a compressed output. -/
def LeastAbove (D : Family I) (x z : Finset I) : Prop :=
  z ∈ D ∧ x ⊆ z ∧ ∀ v ∈ D, x ⊆ v → z ⊆ v

theorem least_iff_trace {D : Family I} (hc : Closed D) (s : Schedule I J)
    {x z : Finset I} (hx : x ∈ compress D s) :
    LeastAbove D x z ↔ z ∈ D ∧ traceRow D z s = x := by
  obtain ⟨u,hu,rfl⟩ := trace_surj s hx
  have inc : traceRow D u s ⊆ u := (trace_iff hc hu hu s).mpr Subset.rfl
  constructor
  · rintro ⟨hz,hs,hm⟩
    have eq := Subset.antisymm (hm u hu inc) ((trace_iff hc hu hz s).mp hs)
    exact ⟨hz, by rw [eq]⟩
  · rintro ⟨hz,he⟩
    rw [← he]
    exact ⟨hz,(trace_iff hc hz hz s).mpr Subset.rfl,
      fun _ hv hs => (trace_iff hc hz hv s).mp hs⟩

variable [Fintype I]

/-- The same original output cannot represent two distinct final outputs. -/
theorem unique_code (F : J → Family I) (hc : ∀ j, Closed (F j))
    (s : Schedule I J) (hv : valid s) {t u z : Finset I}
    (ht : t ∈ product (run F s)) (hu : u ∈ product (run F s))
    (lt : LeastAbove (product F) t z) (lu : LeastAbove (product F) u z) :
    t = u := by
  have conv := product_sub_compress F s hv
  exact ((least_iff_trace (product_closed F hc) s (conv ht)).mp lt).2.symm.trans
    ((least_iff_trace (product_closed F hc) s (conv hu)).mp lu).2

/-- The recovered output lies inside every row of every input containing
the code, even if the rows were chosen independently of one another. -/
theorem recover (F : J → Family I) (hc : ∀ j, Closed (F j))
    (s : Schedule I J) (hv : valid s) {t : Finset I}
    (ht : t ∈ product (run F s)) :
    ∃ z, LeastAbove (product F) t z ∧ traceRow (product F) z s = t ∧
      ∀ j, ∀ y ∈ F j, t ⊆ y → z ⊆ y := by
  have hm := product_sub_compress F s hv ht
  obtain ⟨z,hz,htr⟩ := trace_surj s hm
  have hl := (least_iff_trace (product_closed F hc) s hm).mpr ⟨hz,htr⟩
  refine ⟨z,hl,htr,fun j y hy ht' => ?_⟩
  have hsub : t ⊆ z ∩ y := fun _ h => mem_inter.mpr ⟨hl.2.1 h,ht' h⟩
  exact (hl.2.2 _ (product_stable F hc hz j hy) hsub).trans inter_subset_right

end Orient
