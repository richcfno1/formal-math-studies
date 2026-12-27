import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Smoothed SAM on a quadratic, in coordinates alternating in sign.
The inertial coefficient of the original method is -r / (1+r). -/

noncomputable section
namespace Bounce
open scoped RealInnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  H : E →L[ℝ] E
  m : ℝ
  L : ℝ
  h : ℝ
  c : ℝ
  μ : ℝ
  sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  lower : ∀ x, m * ‖x‖^2 ≤ ⟪H x, x⟫
  upper : ∀ x, ‖H x‖ ≤ L * ‖x‖
  mpos : 0 < m
  Lpos : 0 < L
  hpos : 0 < h
  cpos : 0 < c
  smooth : 0 < μ

namespace Model
variable (P : Model E)

def scale (x : E) : ℝ := Real.sqrt (P.μ^2 + ‖P.H x‖^2)
def loss (x : E) : ℝ := P.h/2 * ⟪P.H x, x⟫ + P.c * P.scale x
def force (x : E) : E := P.h • P.H x + (P.c / P.scale x) • P.H (P.H x)

def potential (x : E) : ℝ := ‖x‖^2 - P.loss x
def energy (r : ℝ) (u v : E) : ℝ := P.potential v + (r/2) * ‖v-u‖^2

def stationary (x : E) : Prop := P.force x = (2 : ℝ) • x

def step (r : ℝ) (u v : E) : E := (1+r)⁻¹ • (P.force v - v + r • u)

def raw (r : ℝ) (u v : E) : E := (1+r)⁻¹ • (v - P.force v + r • u)

def Path (r : ℕ → ℝ) (y : ℕ → E) : Prop :=
  ∀ n, y (n+2) = P.step (r n) (y n) (y (n+1))

def Run (r : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ n, x (n+2) = P.raw (r n) (x n) (x (n+1))

def phase (x : ℕ → E) (n : ℕ) : E := (-1 : ℝ)^n • x n

theorem scale_sq (x : E) : P.scale x ^ 2 = P.μ^2 + ‖P.H x‖^2 :=
  Real.sq_sqrt (by positivity)

theorem scale_ge (x : E) : P.μ ≤ P.scale x :=
  (Real.le_sqrt P.smooth.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem scale_pos (x : E) : 0 < P.scale x := P.smooth.trans_le (P.scale_ge x)

theorem scale_upper (x : E) : P.scale x ≤ P.μ + P.L * ‖x‖ := by
  have hm := P.smooth
  have hl := P.Lpos
  apply Real.sqrt_le_iff.mpr
  have hu := (sq_le_sq₀ (norm_nonneg (P.H x)) (show 0 ≤ P.L * ‖x‖ by positivity)).mpr (P.upper x)
  exact ⟨by positivity, by nlinarith [mul_nonneg hm.le (mul_nonneg hl.le (norm_nonneg x))]⟩

theorem scale_neg (x : E) : P.scale (-x) = P.scale x := by simp [scale]

theorem force_neg (x : E) : P.force (-x) = -P.force x := by
  simp only [force, scale_neg, map_neg, smul_neg, neg_add]

theorem continuous_scale : Continuous P.scale := by unfold scale; fun_prop
theorem continuous_force : Continuous P.force := by
  unfold force
  have hc := P.continuous_scale
  have hn : ∀ x, P.scale x ≠ 0 := fun x => (P.scale_pos x).ne'
  fun_prop

theorem continuous_potential : Continuous P.potential := by
  unfold potential loss scale
  fun_prop

theorem run_phase {x : ℕ → E} {r : ℕ → ℝ} (hx : P.Run r x) : P.Path r (phase x) := by
  intro n
  have hh (v : E) : P.force ((-1 : ℝ)^n • v) = (-1 : ℝ)^n • P.force v := by
    rcases neg_one_pow_eq_or ℝ n with h|h <;> simp [h, force_neg]
  simp only [phase, hx n, pow_succ, mul_smul, neg_one_smul, smul_neg, raw, step, force_neg, hh]
  module

theorem balance {u v w : E} {r : ℝ} (hr : 0 ≤ r) (hw : w = P.step r u v) :
    P.force v = (1+r) • w + v - r • u := by
  rw [hw, step, smul_inv_smul₀ (by linarith : 1+r ≠ 0)]
  abel

end Model
end Bounce
