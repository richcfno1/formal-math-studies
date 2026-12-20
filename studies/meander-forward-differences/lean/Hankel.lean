import Domination

open Real MeasureTheory
noncomputable section
namespace Zhao

variable {n k : ℕ} {a b : ℝ}

theorem quadratic_pos (h : ready n k) (ha : 0 < a^2+b^2) :
    0 < mean (fun v => weight n k v * test a b v) := by
  have he : 96 * ((degree n k:ℝ)+2)^3 * (1/2)^n < 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast (show 96*(degree n k+2)^3 < 2^n from h)
  have hp : 0 < mean (fun v => normalized n k v * test a b v) := by
    have hl := (coercive a b (degree n k)).trans (mul_le_mul_of_nonneg_left
      (integrated n k a b) (by positivity))
    by_contra! hh
    linarith [mul_lt_mul_of_pos_right he ha, mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 24*((degree n k:ℝ)+2)^3) hh]
  have hw : (fun v => weight n k v * test a b v) =
      fun v => (3^n*2^k) * (normalized n k v * test a b v) := by
    ext v; rw [← mul_assoc,scale]
  rw [hw,mean_mul]
  positivity

theorem W_pos (h : ready n k) : 0 < W n k := by
  have hp := quadratic_pos (a := 1) (b := 0) h (by norm_num)
  simp [test] at hp
  exact mul_pos (by norm_num) hp

theorem square_eval (n k : ℕ) (c d : ℝ) :
    2 * mean (fun v => weight n k v * test (-c-d) (4*d) v) =
      d^2 * W (n+2) k - 2*c*d * W (n+1) k + c^2 * W n k := by
  have he : (fun v => weight n k v * test (-c-d) (4*d) v) =
      fun v => d^2 * weight (n+2) k v - 2*c*d * weight (n+1) k v + c^2 * weight n k v := by
    ext v; unfold weight test X;ring
  rw [he,mean_add,mean_sub,mean_mul,mean_mul,mean_mul]
  · unfold W; ring
  all_goals unfold weight X; fun_prop

theorem hankel_pos (h : ready n k) : W (n+1) k ^ 2 < W n k * W (n+2) k := by
  have hd := W_pos h
  have ha : 0 < (-W (n+1) k - W n k)^2 + (4*W n k)^2 := by positivity
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (quadratic_pos h ha)
  rw [square_eval] at hp
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith

def StrictFrom (f : ℕ → ℝ) (N : ℕ) :=
  ∀ n ≥ N, 0 < f n ∧ f (n+1)^2 < f n * f (n+2)

def WeakFrom (f : ℕ → ℝ) (N : ℕ) :=
  ∀ n ≥ N, 0 < f n ∧ f (n+1)^2 ≤ f n * f (n+2)

theorem StrictFrom.weak {f : ℕ → ℝ} {N : ℕ} (h : StrictFrom f N) : WeakFrom f N :=
  fun i hi => ⟨(h i hi).1,(h i hi).2.le⟩

theorem uniform {A : ℕ → ℝ} (h : Source A) (hr : ready n k) :
    0 < delta A k (n+1) ∧ delta A k (n+1+1)^2 < delta A k (n+1) * delta A k (n+1+2) := by
  rw [representation h,representation h,show n+1+2=n+2+1 by omega,representation h]
  exact ⟨W_pos hr,hankel_pos hr⟩

end Zhao
