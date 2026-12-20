import Limit

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

variable {r : ℕ → ℕ} {C J : ℝ}

theorem wide_sum (h : ∀ i, i≤2*r i+1 ∧ r i≤ i) (N : ℕ) :
    (N:ℝ)^2 ≤ 2048*A r 2 N + 1 := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    by_cases t : N=0
    · subst N
      norm_num
      linarith [an r 2 1]
    have z := wide_variance (h (N+1)).1 (h (N+1)).2 (by omega)
    rw [progress]
    unfold V at z
    push_cast at *
    linarith

theorem wide_rate (h : ∀ i, i≤2*r i+1 ∧ r i≤ i) : Rate r (6*4096^2) := by
  filter_upwards [eventually_ge_atTop 2] with N u
  have p : 2 ≤ (N:ℝ) := by exact_mod_cast u
  have v := wide_sum h N
  apply bound (u:=N) (by linarith) (by linarith) (by norm_num) (by norm_num)
  · nlinarith
  rw [mul_right_comm 6, mul_comm _ (N:ℝ)]
  apply cap
  intro i _ b
  have d : (i:ℝ)≤ N := by exact_mod_cast b
  exact (wide_fourth (h i).1 (h i).2).trans (by gcongr)

theorem narrow_sum (h : ∀ i, Narrow B i (r i)) (a : 1≤ C) (b : 0≤ J)
    (q : ∀ i : ℕ, J≤(i:ℝ) → 1≤ r i ∧ (i:ℝ)≤ C*r i) (N : ℕ) :
    (N:ℝ) ≤ 4*B*C*A r 2 N+J := by
  have u : 1≤B := (h 0).1
  induction N with
  | zero => simpa [A] using b
  | succ N ih =>
    by_cases y : J ≤ ((N+1:ℕ):ℝ)
    · have t := narrow_variance (h (N+1)) a (q _ y).1 (q _ y).2
      unfold V at t
      rw [progress]
      push_cast
      linarith
    have w := an r 2 (N+1)
    have z : 0≤4*B*C := by exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith [mul_nonneg z w]

theorem narrow_rate (h : ∀ i, Narrow B i (r i)) (a : 1≤ C) (b : 0≤ J)
    (q : ∀ i : ℕ, J≤(i:ℝ) → 1≤ r i ∧ (i:ℝ)≤ C*r i) :
    Rate r (16*(32*B)^4*(8*B*C)^2) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*J))] with N u v
  have p : 1 ≤ (N:ℝ) := by exact_mod_cast u
  have f : 0<B := by linarith [(h 0).1]
  have g : 0<C := by linarith
  apply bound (u:=1) (by linarith) (by norm_num) (by positivity) (by positivity)
  · linarith [narrow_sum h a b q N]
  rw [one_pow,mul_one,mul_comm]
  exact cap _ _ fun i _ _ => narrow_fourth (h i)

end
end Bins
