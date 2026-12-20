import Average

open Real MeasureTheory
noncomputable section
namespace Zhao

def X (v : ℝ) := 4*v-1
def weight (n k : ℕ) (v : ℝ) := v * X v ^ n * (X v - 1) ^ k
def W (n k : ℕ) := 2 * mean (weight n k)

structure Source (A : ℕ → ℝ) : Prop where
  zero : A 0 = 1
  one : A 1 = 1
  step : ∀ n : ℕ, ((n:ℝ)+2) * A (n+2) =
    2*((n:ℝ)+2) * A (n+1) + 3*n * A n

def delta (A : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => A
  | k+1 => fun n => delta A k (n+1) - delta A k n

def primitive (n : ℕ) (x : ℝ) := sin x * cos x^3 * X (V x)^(n+1)
def combo (n : ℕ) (v : ℝ) :=
  ((n:ℝ)+3)*weight (n+2) 0 v -
    (2*((n:ℝ)+3)*weight (n+1) 0 v + 3*((n:ℝ)+1)*weight n 0 v)

theorem primitive_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n) ((1/2) * combo n (V x)) x := by
  have hx : HasDerivAt (fun z => X (V z)) (4*(↑(2:ℕ) * cos x ^ (2-1:ℕ) * (-sin x))) x :=
    (((hasDerivAt_cos x).pow 2).const_mul 4).sub_const 1
  have h := ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).pow 3)).mul (hx.pow (n+1))
  convert h using 1
  · rfl
  unfold combo weight X V
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.add_sub_cancel,pow_zero,mul_one]
  push_cast
  linear_combination (3*cos x^2*(4*cos x^2-1)^(n+1)+8*(n+1:ℝ)*cos x^4*(4*cos x^2-1)^n) * sin_sq_add_cos_sq x


theorem W_recur (n : ℕ) : ((n:ℝ)+3)*W (n+2) 0 =
    2*((n:ℝ)+3)*W (n+1) 0 + 3*((n:ℝ)+1)*W n 0 := by
  have h : mean (fun v => 1/2 * combo n v) = 0 := by
    rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive n)
      (fun x _ => primitive_deriv n x)]
    · simp [primitive]
    · apply Continuous.intervalIntegrable; unfold combo weight V X; fun_prop
  rw [mean_mul] at h
  unfold combo at h
  rw [mean_sub,mean_add,mean_mul,mean_mul,mean_mul] at h
  · unfold W; linarith
  all_goals unfold weight X; fun_prop

theorem W_one : W 0 0 = 1 := by
  have h : moment 1 = 1/2 := by rw [moment_next 0, moment_zero, ratio];norm_num
  unfold W
  rw [show weight 0 0 = fun v => v by ext; simp [weight]]
  simpa [moment] using congrArg (fun x : ℝ => 2*x) h

theorem W_two : W 1 0 = 2 := by
  have he : weight 1 0 = fun v => 4 * v^2 - v^1 := by ext; unfold weight X;ring
  rw [W,he,mean_sub,mean_mul]
  · change 2 * (4*moment 2-moment 1) = 2
    rw [moment_next 1,moment_next 0,moment_zero]
    norm_num [ratio]
  all_goals fun_prop

def canonical : ℕ → ℝ
  | 0 => 1
  | n+1 => W n 0

theorem canonical_source : Source canonical := by
  refine ⟨rfl,W_one,fun n => ?_⟩
  cases n with
  | zero => norm_num [canonical,W_two,W_one]
  | succ n =>
    simp only [canonical,Nat.cast_succ]
    rw [show (n:ℝ)+1+2=n+3 by ring]
    exact W_recur n

theorem source_unique {A : ℕ → ℝ} (h : Source A) (n : ℕ) : A n = canonical n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h.zero
  | one => exact h.one.trans W_one.symm
  | more n h₁ h₂ =>
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    rw [h.step, canonical_source.step,h₁,h₂]

theorem weight_step (n k : ℕ) : W n (k+1) = W (n+1) k - W n k := by
  have he : weight n (k+1) = fun v => weight (n+1) k v - weight n k v := by
    ext; unfold weight; ring
  rw [W,he,mean_sub,mul_sub]
  · rfl
  all_goals unfold weight X; fun_prop

theorem representation {A : ℕ → ℝ} (h : Source A) (n k : ℕ) :
    delta A k (n+1) = W n k := by
  induction k generalizing n with
  | zero => exact source_unique h _
  | succ k ih => simp only [delta,ih,weight_step]

end Zhao
