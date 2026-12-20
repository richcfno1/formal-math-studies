import Shorten
import Schedules
import Frequencies
import Mathlib.Data.Fintype.Card

/-! # A tensor gap with equal mean frequencies -/

namespace Orient
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Both families have size 3^r. The mean frequency at each coordinate
under the equal mixture is 2/3. The last two fields pin down the optimum
over *all* valid schedules, including incomplete and repeated ones. -/
structure Gap (r : ℕ) (F : Bool → Family I) : Prop where
  points : Fintype.card I = 3 * r
  closed : ∀ j, Closed (F j)
  size : ∀ j, (F j).card = 3^r
  freq : ∀ i, 3 * (hits (F false) i + hits (F true) i) = 4 * 3^r
  distinct : (product F).card = 7^r
  upper : ∀ s : Schedule I Bool, valid s → (common (run F s)).card ≤ 6^r
  lower : ∃ s : Schedule I Bool, valid s ∧ (∀ i, ∃ t ∈ s, t.1 = i) ∧
      (common (run F s)).card = 6^r

theorem base_gap : Gap 1 examplePair := by
  refine ⟨by decide,example_closed,example_card,?_,example_product,example_upper,?_⟩
  · intro i
    rw [example_hits]
    decide
  · obtain ⟨s,hs,_,hc,he⟩ := example_attain
    exact ⟨s,hs,hc,he⟩

theorem Gap.next {r : ℕ} {F : Bool → Family I} (h : Gap r F) :
    Gap (r+1) (blocks F examplePair) := by
  constructor
  · rw [Fintype.card_sum,h.points,Fintype.card_fin,Nat.mul_add,Nat.mul_one]
  · exact fun j => rect_closed (h.closed j) (example_closed j)
  · intro j
    rw [blocks,rect_card,h.size,example_card,Nat.pow_succ]
  · rintro (i|i)
    · rw [blocks,blocks,hits_left,hits_left,example_card,example_card,
        ← Nat.add_mul,← Nat.mul_assoc,h.freq,Nat.pow_succ,Nat.mul_assoc]
    · rw [blocks,blocks,hits_right,hits_right,h.size,h.size,
        ← Nat.mul_add,example_hits,Nat.pow_succ]
      ac_rfl
  · rw [product_blocks,rect_card,h.distinct,example_product,Nat.pow_succ]
  · intro s hs
    obtain ⟨l,rh⟩ := project_valid s hs
    rw [common_factor,Nat.pow_succ]
    exact Nat.mul_le_mul (h.upper _ l) (example_upper _ rh)
  · obtain ⟨s,hs,hc,he⟩ := h.lower
    obtain ⟨t,ht,_,hd,hf⟩ := example_attain
    refine ⟨joinPlan s t,join_valid hs ht,join_covers hc hd,?_⟩
    rw [common_factor,(project_join s t).1,(project_join s t).2,he,hf,Nat.pow_succ]

theorem tensor_gap (r : ℕ) (hr : 0 < r) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (A : Bool → Family U), Gap r A := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨Fin 3,inferInstance,inferInstance,examplePair,base_gap⟩
    obtain ⟨U,f,d,A,ha⟩ := ih (by omega)
    exact ⟨U ⊕ Fin 3,inferInstance,inferInstance,blocks A examplePair,ha.next⟩

end Orient
