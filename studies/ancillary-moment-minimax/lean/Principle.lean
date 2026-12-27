import Sampling
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A maximum principle giving a strict decision-theoretic inequality without integration. -/

noncomputable section
namespace Ancillary

open Set

def op (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1-x^2) * deriv f x - a*x*f x

theorem left_test {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (df : Differentiable ℝ f)
    (h : op a f (-1) ≤ 0) (p : 0 ≤ f 0) :
    ∃ x : ℝ, -1 < x ∧ x < 1 ∧ 0 ≤ op a f x := by
  have b : f (-1) ≤ 0 := by
    unfold op at h
    by_contra! z
    linarith [mul_pos ha z]
  have z : (0 : ℝ) ∈ Icc (-1) 0 := ⟨by norm_num,le_rfl⟩
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,z⟩ df.continuous.continuousOn
  obtain ⟨x,hx,l,m⟩ : ∃ x ∈ Icc (-1 : ℝ) 0, -1 < x ∧ IsMaxOn f (Icc (-1) 0) x := by
    rcases hy.1.eq_or_lt with rfl|l
    · exact ⟨0,z,by norm_num,fun j hj => (hmax hj).trans (b.trans p)⟩
    · exact ⟨y,hy,l,hmax⟩
  have t := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (-1 : ℝ) 0).segment_subset hx (left_mem_Icc.mpr (by norm_num)))
  have d := m.isLocalMaxOn.hasFDerivWithinAt_nonpos (df x).hasDerivAt.hasFDerivAt.hasFDerivWithinAt t
  change (-1 - x) • deriv f x ≤ 0 at d
  rw [smul_eq_mul] at d
  have pos : 0 ≤ deriv f x := by
    by_contra! q
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr l) q]
  refine ⟨x,l,by linarith [hx.2], ?_⟩
  have g : 0 ≤ 1 - x^2 := by nlinarith [hx.2, mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr hx.2)]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ha.le hx.2) (p.trans (m z))).trans (mul_nonneg g pos))

theorem principle {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (df : Differentiable ℝ f)
    (h : ∀ x, -1 ≤ x → x ≤ 1 → op a f x ≤ 0) :
    ∃ x : ℝ, -1 < x ∧ x < 1 ∧ 0 ≤ op a f x := by
  rcases le_total 0 (f 0) with p|p
  · exact left_test ha df (h _ le_rfl (by norm_num)) p
  let g : ℝ → ℝ := fun x => -f (-x)
  have d (x : ℝ) : HasDerivAt g (deriv f (-x)) x := by
    have z := ((df (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
    simpa [g,Function.comp_def, Pi.neg_def] using z
  have e (x : ℝ) : op a g x = op a f (-x) := by
    rw [op, op, (d x).deriv]
    unfold g
    ring
  have b : op a g (-1) ≤ 0 := by rw [e,neg_neg]; exact h _ (by norm_num) le_rfl
  obtain ⟨x,l,u,w⟩ := left_test ha (fun x => (d x).differentiableAt) b
    (show 0 ≤ g 0 by simpa [g] using p)
  exact ⟨-x,by linarith,by linarith,by rwa [e] at w⟩

end Ancillary
