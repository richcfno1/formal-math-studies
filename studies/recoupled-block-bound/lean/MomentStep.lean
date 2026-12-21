import Normalize

/-! # A finite fourth-moment recurrence for one direction of the test -/

namespace BlockBound
open Finset
noncomputable section
variable {Ω I : Type} [Fintype Ω] [LinearOrder I]

def stepVal (S : Ω → Finset I) (y : Ω) (i : I) (x : Ω) : ℝ :=
  coeff S x i * signBit S y i

theorem step_sq (S : Ω → Finset I) (y : Ω) (i : I) (x : Ω) :
    (stepVal S y i x)^2 ≤ (noise S i x)^2 := by
  have hv : 0 ≤ variance S i := mean_nonnegative fun _ => sq_nonneg _
  have hq : 1 ≤ (1 + variance S i)^2 := by nlinarith
  rw [stepVal,mul_pow,signBit_sq,mul_one,coeff,div_pow]
  exact div_le_self (sq_nonneg _) hq

theorem step_bdd (S : Ω → Finset I) (y : Ω) (i : I) (x : Ω) :
    (stepVal S y i x)^2 ≤ 4 := by
  apply (step_sq S y i x).trans
  unfold noise
  nlinarith only [predict_sq S i x, signBit_sq S x i, sq_nonneg (signBit S x i + predict S i x)]

theorem step_zero (S : Ω → Finset I) (y : Ω) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => f x * stepVal S y i x) = 0 := by
  calc
    _ = mean (fun x => signBit S y i * (f x * coeff S x i)) := by
      apply mean_equiv
      intro x
      unfold stepVal
      ring
    _ = 0 := by rw [mean_scale,coeff_zero _ _ _ hf,mul_zero]

theorem step_weighted (S : Ω → Finset I) (y : Ω) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => (f x)^2 * (stepVal S y i x)^2) ≤ mean (fun x => (f x)^2) :=
  (mean_le fun x => mul_le_mul_of_nonneg_left (step_sq S y i x) (sq_nonneg (f x))).trans
    (noise_second S i f hf)

variable [Nonempty Ω]

theorem step_second (S : Ω → Finset I) (y : Ω) (i : I) :
    mean (fun x => (stepVal S y i x)^2) ≤ 1 := by
  have h := step_weighted S y i (fun _ => 1) (by intro _ _ _; rfl)
  simpa only [one_pow,one_mul,mean_const] using h

theorem raise_second (S : Ω → Finset I) (y : Ω) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => (stepVal S y i x + f x)^2) ≤ mean (fun x => (f x)^2) + 1 := by
  have e (x) : (stepVal S y i x + f x)^2 =
      (f x)^2 + 2 * (f x * stepVal S y i x) + (stepVal S y i x)^2 := by ring
  simp only [e,mean_plus,mean_scale,step_zero _ _ _ _ hf,mul_zero,add_zero]
  exact add_le_add (le_refl _) (step_second S y i)

theorem fourth_step_real (a d : ℝ) (h : d^2 ≤ 4) :
    (d+a)^4 ≤ a^4 + 4 * (a^3 * d) + 8 * (a^2 * d^2) + 12 * d^2 := by
  nlinarith only [sq_nonneg (a*d-d^2), mul_le_mul_of_nonneg_left h (sq_nonneg d)]

theorem raise_fourth (S : Ω → Finset I) (y : Ω) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => (stepVal S y i x + f x)^4) ≤
    mean (fun x => (f x)^4) + 8 * mean (fun x => (f x)^2) + 12 := by
  have hc : PastFn S i (fun x => (f x)^3) := by
    intro x z hh
    simp only [hf x z hh]
  apply (mean_le fun x => fourth_step_real (f x) _ (step_bdd S y i x)).trans
  simp only [mean_plus,mean_scale]
  have z := step_zero S y i _ hc
  linarith only [z,step_second S y i,step_weighted S y i _ hf]

end
end BlockBound
