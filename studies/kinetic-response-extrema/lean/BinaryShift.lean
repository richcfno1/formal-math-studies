import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Coupling two log likelihood ratios

For positive A, B and T = A+B, write x = log(q/p) and
y = log((1-p)/(1-q)). The desired divergences would force
p = (y-A)/(x+y) and q = (y+B)/(x+y). Substitution into the
ratios gives two scalar equations on x and y. Their composition
preserves an explicit compact interval in the positive half-line.
-/

open Set
noncomputable section
namespace Kinetic

def binaryShift (T x : ℝ) := T / (Real.exp x - 1)

theorem binaryShift_pos {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    0 < binaryShift T x :=
  div_pos hT (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))

theorem binaryShift_anti {T x y : ℝ} (hT : 0 < T) (hx : 0 < x) (h : x ≤ y) :
    binaryShift T y ≤ binaryShift T x :=
  div_le_div_of_nonneg_left hT.le (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
    (sub_le_sub_right (Real.exp_monotone h) 1)

theorem binaryShift_continuous {s : Set ℝ} {f : ℝ → ℝ} (T : ℝ)
    (hf : ContinuousOn f s) (hp : ∀ u ∈ s, 0 < f u) :
    ContinuousOn (fun u => binaryShift T (f u)) s :=
  continuousOn_const.div (hf.rexp.sub continuousOn_const)
    (fun u hu => (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hp u hu))).ne')

theorem binaryShift_pair {A B T : ℝ} (ha : 0 < A) (hb : 0 < B) (hT : 0 < T) :
    ∃ x y : ℝ, B < x ∧ A < y ∧ y - A = binaryShift T x ∧ x - B = binaryShift T y := by
  let c := B + binaryShift T A
  let f (x : ℝ) := A + binaryShift T x
  let g (x : ℝ) := B + binaryShift T (f x)
  have hbc : B ≤ c := le_add_of_nonneg_right (binaryShift_pos hT ha).le
  have hl : B ∈ Icc B c := left_mem_Icc.mpr hbc
  have hr : c ∈ Icc B c := right_mem_Icc.mpr hbc
  have hp (u : ℝ) (hu : u ∈ Icc B c) : A < f u :=
    lt_add_of_pos_right _ (binaryShift_pos hT (hb.trans_le hu.1))
  have hf : ContinuousOn f (Icc B c) :=
    continuousOn_const.add (binaryShift_continuous T continuousOn_id
      (fun _ hu => hb.trans_le hu.1))
  have hg : ContinuousOn g (Icc B c) :=
    continuousOn_const.add (binaryShift_continuous T hf (fun u hu => ha.trans (hp u hu)))
  have hlo : id B ≤ g B :=
    le_add_of_nonneg_right (binaryShift_pos hT (ha.trans (hp B hl))).le
  have hhi : g c ≤ id c :=
    add_le_add_right (binaryShift_anti hT ha (hp c hr).le) B
  obtain ⟨x,hx,he⟩ := isPreconnected_Icc.intermediate_value₂ hl hr continuousOn_id hg hlo hhi
  change x = B + binaryShift T (f x) at he
  exact ⟨x, f x, (lt_add_of_pos_right _ (binaryShift_pos hT (ha.trans (hp x hx)))).trans_eq he.symm,
    hp x hx, add_sub_cancel_left _ _, (sub_eq_iff_eq_add'.mpr he)⟩

end Kinetic
