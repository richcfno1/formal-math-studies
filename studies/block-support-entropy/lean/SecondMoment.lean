import SupportRank
import Weights

namespace BlockBound
open Finset

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]

theorem rank_avg (L : ℝ) (W B : Ω → I → ℝ) (R : Ω → Ω → ℝ)
    (eq : ∀ x y, R x y = L - (∑ i, W x i * B y i) - (∑ i, W y i * B x i))
    (diag : ∀ x, R x x = L) :
    L^2 ≤ ((Fintype.card I : ℝ)+1) * mean (fun p : Ω × Ω => R p.1 p.2 ^ 2) := by
  have h := support_rank L W B R eq diag
  rw [mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← mul_div_assoc]
  have hp : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ (mul_pos hp hp)]
  convert h using 1
  ring

variable [DecidableEq I]

theorem square_upper (S : Ω → Finset I) (R : Ω → Ω → ℝ) (L : ℝ) (pos : 0 ≤ L)
    (rangeR : ∀ x y, 0 ≤ R x y ∧ R x y ≤ L)
    (cut : ∀ x y, -Real.log (price S (S x ∪ S y)) ≤ R x y)
    (avg : mean (fun x => mean (fun y => R x y)) ≤ info S) :
    mean (fun p : Ω × Ω => R p.1 p.2 ^ 2) ≤
      (L + Fintype.card I * Real.log 2) * info S -
      L * (info (joinLabels S) - Real.log 2) := by
  let e := fun p : Ω × Ω => -Real.log (price S (joinLabels S p))
  let b := (Fintype.card I : ℝ) * Real.log 2
  have q (p : Ω × Ω) : R p.1 p.2 ^ 2 ≤ (L + b) * R p.1 p.2 - L * e p :=
    cell_sq (cut p.1 p.2) (price_cap S _) (rangeR p.1 p.2).1 (rangeR p.1 p.2).2
  have c : info (joinLabels S) - Real.log 2 ≤ mean e :=
    sub_le_iff_le_add.mpr (info_cross (joinLabels S) (price S) (price_pos S) (price_norm S))
  apply (mean_le q).trans
  rw [mean_minus, mean_scale, mean_scale, mean_pair R]
  have pb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  exact sub_le_sub (mul_le_mul_of_nonneg_left avg (add_nonneg pos pb))
    (mul_le_mul_of_nonneg_left c pos)

theorem weight_bound (S : Ω → Finset I) (hs : Sparse S)
    (W : Ω → I → ℝ) (p : ∀ x i, 0 ≤ W x i)
    (e : ∀ x, (∑ i, W x i) = Real.log (count S (S x)))
    (self : ∀ x, reveal S W x x = 0)
    (joint : ∀ x y, reveal S W x y + reveal S W y x ≤ Real.log (count S (S x ∪ S y)))
    (closed : ∀ x y, 0 < count S (S x ∪ S y)) :
    let L := Real.log (Fintype.card Ω)
    L ^ 2 ≤ ((Fintype.card I : ℝ)+1) *
      ((L + Fintype.card I * Real.log 2) * info S -
        L * (info (joinLabels S) - Real.log 2)) := by
  intro L
  let R := fun x y => L - reveal S W x y - reveal S W y x
  have nonneg (x y) : 0 ≤ reveal S W x y :=
    sum_nonneg fun i _ => mul_nonneg (p x i)
      (by unfold absent; split <;> norm_num)
  have le (x y) : Real.log (count S (S x ∪ S y)) ≤ L := by
    apply Real.log_le_log (Nat.cast_pos.mpr (closed x y))
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans (card_univ.le)
  have low (x y) : L - Real.log (count S (S x ∪ S y)) ≤ R x y := by
    unfold R
    linarith only [joint x y]
  have rangeR (x y) : 0 ≤ R x y ∧ R x y ≤ L :=
    ⟨(sub_nonneg.mpr (le x y)).trans (low x y),
      (sub_le_self _ (nonneg y x)).trans (sub_le_self _ (nonneg x y))⟩
  have cut (x y) := (price_le S _ (closed x y)).trans (low x y)
  have pos : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  apply (rank_avg L W (absent S) R (fun _ _ => rfl) (fun x => by simp [R,self])).trans
  exact mul_le_mul_of_nonneg_left
    (square_upper S R L pos rangeR cut (reveal_avg S hs W p e)) (by positivity)

end BlockBound
