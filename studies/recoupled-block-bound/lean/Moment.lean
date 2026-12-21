import MomentStep
import Fourth

/-! # A uniform estimate for the symmetric test under independent draws -/

namespace BlockBound
open Finset
noncomputable section
variable {Ω I : Type} [Fintype Ω] [LinearOrder I]

variable [Nonempty Ω]

theorem direction_moments (S : Ω → Finset I) (y : Ω) (s : Finset I) :
    mean (fun x => (∑ j ∈ s, stepVal S y j x)^2) ≤ s.card ∧
    mean (fun x => (∑ j ∈ s, stepVal S y j x)^4) ≤ 12 * (s.card : ℝ)^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp [mean_const]
  | @insert i s h ih =>
    have ni : i ∉ s := fun hi => (lt_irrefl i) (h i hi)
    let f := fun x => ∑ j ∈ s, stepVal S y j x
    have hf : PastFn S i f := by
      intro x z hx
      apply sum_congr rfl
      intro j hj
      have hh : coeff S x j = coeff S z j := earlier_coeff S (h j hj) x z hx
      rw [stepVal,stepVal,hh]
    simp only [sum_insert ni,card_insert_of_notMem ni,Nat.cast_add,Nat.cast_one]
    exact ⟨(raise_second S y i f hf).trans (add_le_add ih.1 le_rfl),
      (raise_fourth S y i f hf).trans (by
        unfold f
        nlinarith only [ih.1,ih.2,show (0:ℝ) ≤ s.card from Nat.cast_nonneg _])⟩

theorem sym_four (a b : ℝ) : (a+b)^4 ≤ 8*a^4 + 8*b^4 := by
  nlinarith only [sq_nonneg (a^2-b^2), sq_nonneg ((a-b)^2)]

variable [Fintype I]

theorem innovation_fourth (S : Ω → Finset I) :
    fourth (innov S (coeff S)) ≤ 192 * (Fintype.card I : ℝ)^2 := by
  let D := fun x y => (∑ j, stepVal S y j x)^4
  have hp : mean (fun y => mean (fun x => D x y)) ≤ 12 * (Fintype.card I : ℝ)^2 := by
    apply (mean_le fun y => (direction_moments S y univ).2).trans
    rw [card_univ,mean_const]
  have pt (x y) : (innov S (coeff S) x y)^4 ≤ 8 * D x y + 8 * D y x := by
    rw [innov,sum_add_distrib]
    exact sym_four _ _
  unfold fourth
  apply (mean_le fun z : Ω × Ω => pt z.1 z.2).trans
  rw [mean_pair (fun x y => 8 * D x y + 8 * D y x)]
  simp only [mean_plus,mean_scale]
  rw [mean_swap D] at hp
  rw [mean_swap D]
  linarith

end
end BlockBound
