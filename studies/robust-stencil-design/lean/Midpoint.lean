import Derivatives

/-! A quantitative reverse inequality for inter-node gaps. -/

noncomputable section
namespace Stencil
open Finset

def gm (a b : ℝ) : ℝ := Real.sqrt (a*b)

def middle {I : Type*} (x y : Nodes I) : Nodes I := fun i => gm (x i) (y i)

theorem gm_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ c) (g : b ≤ d) :
    gm a b ≤ gm c d :=
  Real.sqrt_le_sqrt (mul_le_mul h g hb (ha.trans h))

theorem gm_self {a : ℝ} (h : 0 ≤ a) : gm a a = a := Real.sqrt_mul_self h

theorem gm_strict {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < c) (g : b < d) :
    gm a b < gm c d :=
  Real.sqrt_lt_sqrt (mul_nonneg ha.le hb.le) (mul_lt_mul h g.le hb (ha.trans h).le)

theorem gm_scale {t a b : ℝ} (ht : 0 ≤ t) : gm (t*a) (t*b) = t * gm a b := by
  unfold gm
  rw [show t*a*(t*b) = t^2*(a*b) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]

theorem gm_am {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2*gm a b ≤ a+b := by
  have ht : gm a b ≤ (a+b)/2 := Real.sqrt_le_iff.mpr
    ⟨by linarith,by nlinarith [sq_nonneg (a-b)]⟩
  linarith

theorem gm_cap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 1) (g : b ≤ 1) :
    gm a b ≤ 1 := (gm_mono ha hb h g).trans_eq (gm_self zero_le_one)

theorem gm_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : gm a b ^ 2 = a*b :=
  Real.sq_sqrt (mul_nonneg ha hb)

theorem slack_scalar {A B u v : ℝ}
    (ha : 0 ≤ A) (_hb : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha' : A ≤ 1) (hb' : B ≤ 1) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (h : A^2 - B^2 = (u-v)^2) :
    (1 + (u^2-v^2)^2/8)*B ≤ A := by
  have ht : B ≤ A := by nlinarith [sq_nonneg (u-v)]
  have hm : (u^2-v^2)^2 ≤ 4*(u-v)^2 := by
    rw [show u^2-v^2=(u-v)*(u+v) by ring,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith : (u+v)^2 ≤ 4) (sq_nonneg _)
  have he : A^2-B^2 ≤ 2*(A-B) := by
    nlinarith [mul_le_mul_of_nonneg_left (show A+B ≤ 2 by linarith) (sub_nonneg.mpr ht)]
  linarith only [h,he,hm,mul_le_of_le_one_right (sq_nonneg (u^2-v^2)) hb']

variable {I : Type*} [LinearOrder I] {x y : Nodes I}

theorem gm_grid (hx : Grid x) (hy : Grid y) : Grid (middle x y) := by
  constructor
  · exact fun i j hij => gm_strict (hx.2 i).1 (hy.2 i).1 (hx.1 hij) (hy.1 hij)
  intro i
  exact ⟨Real.sqrt_pos.mpr (mul_pos (hx.2 i).1 (hy.2 i).1),
    gm_cap (hx.2 i).1.le (hy.2 i).1.le (hx.2 i).2 (hy.2 i).2⟩

def cross (x y : Nodes I) (i j : I) : ℝ := (x i*y j - x j*y i)^2/8

theorem gap_gain (hx : Grid x) (hy : Grid y) (i j : I) :
    (1+cross x y i j) * gm (gap x i j) (gap y i j) ≤ gap (middle x y) i j := by
  have hu (a b : I) := gm_sq (hx.2 a).1.le (hy.2 b).1.le
  have hv (a b : I) := gm_cap (hx.2 a).1.le (hy.2 b).1.le (hx.2 a).2 (hy.2 b).2
  have ha : gm (x i) (y i)*gm (x j) (y j) = gm (x i) (y j)*gm (x j) (y i) := by
    unfold gm
    rw [← Real.sqrt_mul (mul_pos (hx.2 i).1 (hy.2 i).1).le,
      ← Real.sqrt_mul (mul_pos (hx.2 i).1 (hy.2 j).1).le]
    congr 1
    ring
  have hb : gap x i j*gap y i j = (x i-x j)*(y i-y j) := by
    unfold gap
    rcases le_total i j with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hx.1.monotone h)),
        abs_of_nonpos (sub_nonpos.mpr (hy.1.monotone h)),neg_mul_neg]
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.1.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr (hy.1.monotone h))]
  have hc : 0 ≤ gap x i j := abs_nonneg _
  have hd : 0 ≤ gap y i j := abs_nonneg _
  rw [cross,← hu i j,← hu j i]
  apply slack_scalar (abs_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (gap_max (gm_grid hx hy) _ _) (gm_cap hc hd (gap_max hx i j) (gap_max hy i j)) (hv i j) (hv j i)
  change |middle x y i - middle x y j| ^ 2 - gm (gap x i j) (gap y i j) ^ 2 =
    (gm (x i) (y j) - gm (x j) (y i)) ^ 2
  rw [gm_sq hc hd,hb,sq_abs]
  unfold middle
  linarith only [ha,hu i i,hu i j,hu j i,hu j j]

theorem gap_compare (hx : Grid x) (hy : Grid y) (i j : I) :
    gm (gap x i j) (gap y i j) ≤ gap (middle x y) i j := by
  have hc : 0 ≤ cross x y i j := by unfold cross; positivity
  exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith : 1 ≤ 1+cross x y i j)).trans
    (gap_gain hx hy i j)

end Stencil
