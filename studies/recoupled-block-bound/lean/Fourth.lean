import FamilyTest

/-! # Finite correction in terms of the fourth moment -/

namespace BlockBound
open Finset
noncomputable section

theorem clip_four {x t : ℝ} (ht : 0 < t) :
    max 0 (x-t) ≤ x^4 / t^3 := by
  rw [le_div_iff₀ (pow_pos ht _)]
  rcases le_total x t with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_mul]
    exact by positivity
  rw [max_eq_right (sub_nonneg.mpr h)]
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self x ht.le) (pow_pos ht 3).le)
  calc
    _ ≤ x * x^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 3) (ht.le.trans h)
    _ = _ := by ring

def fourth {Ω : Type} [Fintype Ω] (Q : Ω → Ω → ℝ) :=
  mean (fun z : Ω × Ω => (Q z.1 z.2)^4)

def residual {Ω D : Type} [Fintype Ω] [DecidableEq D]
    (tag : Ω → D) (t B : ℝ) :=
  let L := Real.log (Fintype.card Ω)
  max 0 (L - t * info tag - L * (B / t^3))

theorem residual_le {Ω D : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq D]
    (tag : Ω → D) (Q : Ω → Ω → ℝ) (t B : ℝ) (ht : 0 < t) (hb : fourth Q ≤ B) :
    residual tag t B ^ 2 ≤ remaining tag Q t ^ 2 := by
  let L := Real.log (Fintype.card Ω)
  have lp : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have he : mean (fun z : Ω × Ω => max 0 (Q z.1 z.2 - t)) ≤ B/t^3 := by
    apply (mean_le (fun z : Ω × Ω => clip_four (x := Q z.1 z.2) ht)).trans
    apply le_trans _ (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ t^3))
    apply le_of_eq
    simp only [fourth,mean,← sum_div]
    rw [div_right_comm]
  apply pow_le_pow_left₀ (le_max_left _ _)
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left he lp) _)

end
end BlockBound
