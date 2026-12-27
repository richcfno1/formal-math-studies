import Bounded

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

def hell (P Q : I → ℝ) := ∑ i, (√(P i) - √(Q i)) ^ 2

theorem root_remainder {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cell x y = (√x - √y)^2 + 2 * √x * cell (√x) (√y) := by
  rw [cell, cell, log_div hx.ne' hy.ne', log_div (sqrt_pos_of_pos hx).ne'
    (sqrt_pos_of_pos hy).ne', log_sqrt hx.le, log_sqrt hy.le]
  linear_combination (1 - log x + log y) * sq_sqrt hx.le - sq_sqrt hy.le

theorem hell_le (hp : prob P) (hq : prob Q) : hell P Q ≤ kl P Q := by
  rw [kl_cells hp hq]
  refine sum_le_sum fun i _ => ?_
  rw [root_remainder (hp.1 i) (hq.1 i)]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (cell_nonneg (sqrt_pos_of_pos (hp.1 i)) (sqrt_pos_of_pos (hq.1 i))))

theorem hell_comm (P Q : I → ℝ) : hell P Q = hell Q P := by
  exact sum_congr rfl fun _ _ => by ring

theorem reversible_stability (h : Fits s W) (ht : 0 ≤ t) :
    s.cap * (low s t + high s t) * hell (left s W) (right s W) ≤
      cost s W t - floorCost s t := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := parametrization.mp h
  rw [recover_left, recover_right, production_identity s hp hq ht, curve, add_sub_cancel_left,
    mul_assoc, add_mul, add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hell_le hp hq) (hi_pos s ht).le)
    (mul_le_mul_of_nonneg_left ((hell_comm P Q).le.trans (hell_le hq hp)) (lo_pos s ht).le))
    s.pos.le

theorem balanced_base (h : Fits s W) : left s W = right s W ↔
    ∀ i, (W i).A = (W i).C ∧ (W i).B = (W i).D := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := parametrization.mp h
  rw [recover_left, recover_right]
  constructor
  · rintro rfl i
    have h0 := build_current s P P 0 i
    simp only [inward, outward, mid, low, high, zero_mul, add_zero, mul_one,
      sub_add_cancel, one_mul, sub_self, sub_eq_zero] at h0
    exact ⟨h0.1.symm, h0.2⟩
  · intro h
    funext i
    have hh := (build_current s P Q 0 i).1
    simp only [inward, mid, low, high, zero_mul, add_zero, mul_one, sub_add_cancel, one_mul,
      (h i).1, sub_self] at hh
    exact mul_left_cancel₀ s.pos.ne' (sub_eq_zero.mp hh.symm)

theorem one_path [Subsingleton I] (h : Fits s W) (ht : 0 ≤ t) :
    cost s W t = floorCost s t := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := parametrization.mp h
  apply (curve_floor s hp hq ht).2.mpr
  funext i
  have he (x : I → ℝ) : ∑ j, x j = x i :=
    sum_eq_single_of_mem i (mem_univ _) fun j _ hj => (hj (Subsingleton.elim j i)).elim
  exact (he P).symm.trans (hp.2.trans (hq.2.symm.trans (he Q)))

end Kinetic
