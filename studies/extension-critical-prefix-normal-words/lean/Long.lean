import Moment

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem simple_moment (I : Finset (Fin n)) {r : ℝ} (hr : |r| ≤ 1) :
    avg (fun w => exp (r * S I w)) ≤ exp ((I.card:ℝ) * r^2) := by
  let θ := fun i => if i ∈ I then r else 0
  have hθ (i : Fin n) : |θ i| ≤ 1 := by unfold θ; split <;> simp [hr]
  have m := moment (μ := fun _ => 0) (fun _ => by simp) hθ
  have e (w : Word n) : Z θ w = r * S I w := by
    simp [Z,S,θ,ite_mul,mul_sum]
  have g : (∑ i, ((0:ℝ)*θ i + θ i^2)) = (I.card : ℝ)*r^2 := by
    simp [θ,ite_pow]
  rw [g] at m
  simpa [e,W] using m

theorem subset_sum (I : Finset (Fin n)) {r : ℝ} (hr : |r| ≤ 1)
    (hbig : 1 ≤ (I.card:ℝ)*r^2) {D : Word n → Prop} (hs : ∀ w, D w → Normal w)
    (hp : exp (-(I.card:ℝ)*r^2) ≤ prob (n := n) Normal) :
    r * avg (fun w => flag (D w) * S I w) ≤
      (3 * (I.card:ℝ) * r^2) * prob (n := n) Normal := by
  let u := 2 * (I.card:ℝ) * r^2
  have pt (w : Word n) :
      r * (flag (D w) * S I w) + (1-u)*flag (D w) ≤ exp (-u)* exp (r*S I w) := by
    by_cases h : D w
    · rw [flag_true h,one_mul,mul_one,← exp_add]
      exact le_trans (le_of_eq (by ring)) (add_one_le_exp _)
    rw [flag_false h]
    simp only [zero_mul,mul_zero,add_zero]
    positivity
  have h := avg_le pt
  rw [avg_add,avg_mul,avg_mul,avg_mul] at h
  have e := mul_le_mul_of_nonneg_left (simple_moment I hr) (exp_pos (-u)).le
  rw [← exp_add,show -u+(I.card:ℝ)*r^2 = -(I.card:ℝ)*r^2 by unfold u; ring] at e
  have c := h.trans (e.trans hp)
  have b := mul_le_mul_of_nonneg_left (prob_le hs) (show 0 ≤ u by unfold u; positivity)
  change r * _ + (1-u) * prob D ≤ _ at c
  unfold u at c b
  linarith [prob_nonneg D,mul_le_mul_of_nonneg_right hbig (prob_nonneg (n := n) Normal)]

theorem long_est {L : ℕ} (hL : L+L ≤ n) (hl : 0 < L) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hbig : 1 ≤ (L:ℝ)*r^2) (hp : exp (-(L:ℝ)*r^2) ≤ prob (n := n) Normal) :
    prob (n := n) (Long L) ≤ 9 * r * prob (n := n) Normal := by
  have car : (tail n L).card = L := seg_card (by omega)
  have ab := show |r| ≤ 1 by rwa [abs_of_pos hr]
  have u := subset_sum (tail n L) ab (by rwa [car]) (D := Long L) (fun _ h => h.1)
    (by rwa [car])
  have v := subset_sum (tail n L) (r := -r) (by rwa [abs_neg])
    (by rwa [car,neg_sq]) (D := Normal) (fun _ h => h) (by rwa [car,neg_sq])
  rw [car] at u v
  rw [neg_sq] at v
  have a := avg_le (long_point hL)
  rw [avg_mul,avg_add,avg_mul,pivot_mean hL] at a
  have b := mul_le_mul_of_nonneg_left a hr.le
  have neg : avg (fun w => flag (Normal w) * -S (tail n L) w) =
      -avg (fun w => flag (Normal w) * S (tail n L) w) := by
    simp [avg,sum_neg_distrib,neg_div]
  rw [neg] at b
  apply le_of_mul_le_mul_left _ (show 0 < r*(L:ℝ) by positivity)
  unfold prob at *
  linarith

end
end PN
