import Draw
import Moment
import Jensen

/-! # Counting the realized outputs of repeated intersections -/

namespace TracePower

open Finset
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

theorem fibre (X : Ω → Finset ι) (hb : Balanced X) (hp : PairBound X)
    (r : ℕ) (A : Finset ι) :
    (univ.filter fun w => draw X r w = A).card * (1 + A.card)^r ≤
    Fintype.card Ω ^ r := by
  have hs : (univ.filter fun w => draw X r w = A) ⊆
      (univ.filter fun w => A ⊆ draw X r w) := by
    intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.ge⟩
  refine (Nat.mul_le_mul_right _ (card_le_card hs)).trans ?_
  rw [draw_count, ← mul_pow]
  exact Nat.pow_le_pow_left (moment X hb hp A) r

/-- Every possible output contributes at most one word space to the weighted count. -/
theorem price (T : Finset (Finset ι)) (X : Ω → Finset ι)
    (hb : Balanced X) (hp : PairBound X) (r : ℕ)
    (hx : ∀ w, draw X r w ∈ T) :
    (∑ w, (1 + (draw X r w).card)^r) ≤ T.card * (Fintype.card Ω)^r := by
  rw [← sum_fiberwise_of_maps_to (t := T) (g := draw X r) (fun w _ => hx w)]
  calc
    _ ≤ ∑ _ ∈ T, (Fintype.card Ω)^r := by
      apply sum_le_sum
      intro A _
      rw [sum_const_nat (m := (1+A.card)^r) (fun w hw => by rw [(mem_filter.mp hw).2])]
      exact fibre X hb hp r A
    _ = _ := by simp

/-- No division or logarithm is used in the finite bound. -/
theorem power_bound [Nonempty Ω] (T : Finset (Finset ι)) (X : Ω → Finset ι)
    (hb : Balanced X) (hp : PairBound X) (r : ℕ)
    (hx : ∀ w, draw X r w ∈ T) :
    (2^r + Fintype.card ι)^r ≤ T.card * (2^r)^r := by
  let W := Fintype.card Ω ^ r
  let S := ∑ w, (1 + (draw X r w).card)
  have hw : 0 < W := Nat.pow_pos Fintype.card_pos
  have hj := power_mean (fun w => 1 + (draw X r w).card) r
  rw [Fintype.card_fun, Fintype.card_fin] at hj
  have he : 2^r * S = (2^r + Fintype.card ι) * W := draw_size X hb r
  have h₁ : S^r ≤ T.card * W^r := by
    apply Nat.le_of_mul_le_mul_right _ hw
    refine hj.trans ?_
    refine (Nat.mul_le_mul_right _ (price T X hb hp r hx)).trans ?_
    change T.card * W * W^r ≤ T.card * W^r * W
    rw [mul_right_comm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) hw)
  calc
    _ = (2^r * S)^r := by rw [he, mul_pow]
    _ = S^r * (2^r)^r := by rw [mul_pow, mul_comm]
    _ ≤ T.card * W^r * (2^r)^r := Nat.mul_le_mul_right _ h₁
    _ = _ := mul_right_comm _ _ _

theorem trace_bound [Nonempty Ω] (T : Finset (Finset ι)) (hc : Closed T)
    (X : Ω → Finset ι) (hx : ∀ x, X x ∈ T) (hb : Balanced X) (hp : PairBound X)
    (r : ℕ) (hr : 0 < r) :
    (2^r + Fintype.card ι)^r ≤ T.card * (2^r)^r :=
  power_bound T X hb hp r (draw_closed T hc X hx r hr)

end TracePower
