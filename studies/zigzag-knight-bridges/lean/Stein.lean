import Flux
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Zigzag
noncomputable section

abbrev Fn := ℝ → ℝ → ℝ → ℝ
def E (n : ℕ) (f : Fn) := avg n fun i => f (s n i) (t n) (r n)

theorem shift_sum {n : ℕ} (hn : 5 ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), W n (i+2) * f (i+2) =
      ∑ i ∈ range (n+1), W n i * f i := by
  let g := fun i => W n i * f i
  have hx : ∑ i ∈ range 2, g i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    simp [g,W_small (show 2*i < n by omega)]
  have hy : ∑ i ∈ range 2, g (n+1+i) = 0 := by
    apply sum_eq_zero
    intro i _
    have h : W n (n+1+i) = 0 := by
      by_contra H
      have := (support H).1
      omega
    simp [g,h]
  have H := sum_range_add g 2 (n+1)
  rw [add_comm 2 (n+1),sum_range_add g (n+1) 2,hx,hy,add_zero,zero_add] at H
  change ∑ i ∈ range (n+1), g (i+2) = _
  rw [H]
  exact sum_congr rfl (fun i _ => by rw [add_comm])

theorem stein {n : ℕ} (hn : 5 ≤ n) {f g h : Fn} {c : ℝ}
    (H : ∀ x : ℝ, 0 ≤ x →
      f x (t n) (r n) = c + t n * g x (t n) (r n) +
      dn x (t n) (r n) * h x (t n) (r n) -
      up x (t n) (r n) * h (x+4*t n) (t n) (r n)) :
    E n f = c + t n * E n g := by
  let v := fun i => dn (s n i) (t n) (r n) * h (s n i) (t n) (r n)
  have hp (i : ℕ) :
      W n i * f (s n i) (t n) (r n) = W n i * c +
      t n * (W n i * g (s n i) (t n) (r n)) + W n i * v i -
      W n (i+2) * v (i+2) := by
    unfold v
    rw [← mul_assoc (W n (i+2)),← balance hn,s_next]
    by_cases h0 : W n i = 0
    · simp [h0]
    rw [H _ (s_bounds h0).1]
    ring
  unfold E avg
  simp_rw [hp]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    shift_sum hn v,add_sub_cancel_right,← sum_mul,← mul_sum]
  change (mass n * c + _)/mass n = _
  have h0 := (mass_pos hn).ne'
  field_simp

theorem E_bound {n : ℕ} (hn : 5 ≤ n) {f : Fn} {c : ℝ}
    (H : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |f x (t n) (r n)| ≤ c) :
    |E n f| ≤ c := by
  unfold E avg
  rw [abs_div,abs_of_pos (mass_pos hn),div_le_iff₀ (mass_pos hn),mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hw : W n i = 0
  · simp [hw]
  rw [abs_mul,abs_of_nonneg (W_nonneg _ _),mul_comm c]
  exact mul_le_mul_of_nonneg_left (H _ (s_bounds hw).1 (s_bounds hw).2) (W_nonneg _ _)

end
end Zigzag
