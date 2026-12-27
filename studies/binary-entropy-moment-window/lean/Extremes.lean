import Curvature

/-! Both extrema have a unique skew parameter, with global stability. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {z y κ : ℝ} {M : Law} {f : ℝ → ℝ}

theorem low_cont (W : Window) (hf : ContinuousOn f (Icc (-W.a) W.b)) :
    ContinuousOn (low W f) (band W) := by
  have hm : Continuous (mid W) := by unfold mid;fun_prop
  have h1 := hf.comp hm.continuousOn (s := band W) (fun z hz => Ioo_subset_Icc_self (mid_in hz))
  have ha (z) (h : z ∈ band W) : W.a+mid W z ≠ 0 := by linarith [(mid_in h).1]
  have hb (z) (h : z ∈ band W) : W.b-mid W z ≠ 0 := (sub_pos.mpr (mid_in h).2).ne'
  have hc := (add_pos W.pa W.pb).ne'
  unfold low
  simp_rw [lobatto_value]
  have hm' := hm.continuousOn (s := band W)
  have h2 : ContinuousOn (fun z => W.a+mid W z) (band W) := continuousOn_const.add hm'
  have h3 : ContinuousOn (fun z => W.b-mid W z) (band W) := continuousOn_const.sub hm'
  have h4 : ContinuousOn (fun z => W.v+W.b*mid W z) (band W) :=
    continuousOn_const.add (continuousOn_const.mul hm')
  have h5 : ContinuousOn (fun z => W.v-W.a*mid W z) (band W) :=
    continuousOn_const.sub (continuousOn_const.mul hm')
  exact (((h4.div (h2.mul continuousOn_const)
    (fun z hz => mul_ne_zero (ha z hz) hc)).mul continuousOn_const).add
    ((continuousOn_const.div (h2.mul h3)
      (fun z hz => mul_ne_zero (ha z hz) (hb z hz))).mul h1)).add
    ((h5.div (continuousOn_const.mul h3)
      (fun z hz => mul_ne_zero hc (hb z hz))).mul continuousOn_const)

structure Apex (W : Window) (f : ℝ → ℝ) (z : ℝ) : Prop where
  mem : z ∈ band W
  best : ∀ y ∈ band W, high W f y ≤ high W f z

structure FloorAt (W : Window) (f : ℝ → ℝ) (z : ℝ) : Prop where
  mem : z ∈ band W
  best : ∀ y ∈ band W, low W f z ≤ low W f y

theorem upper_global (hf : Control W f κ) (hz : Apex W f z) (h : Slice W y M) :
    avg M f + κ*(avg M (square W y)+W.v*(z-y)^2) ≤ high W f z := by
  have he := bowl_gap (upper_shape hf) hz.mem (fun i hi => neg_le_neg (hz.best i hi))
    (feasible_band h)
  linarith only [he,hf.up h]

theorem lower_global (hf : Control W f κ) (hz : FloorAt W f z) (h : Slice W y M) :
    low W f z + κ*(avg M (pinned W y)+(W.v^2/slack W)*(z-y)^2) ≤ avg M f := by
  have he := bowl_gap (lower_shape hf) hz.mem hz.best (feasible_band h)
  linarith only [he,hf.down h]

theorem apex_unique (hf : Control W f κ) : ∃! z, Apex W f z := by
  obtain ⟨z,hz,hg⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (separated W).le) (gauss_cont W hf.cont)
  have hh : Apex W f z := ⟨hz,fun _ hi => hg hi⟩
  refine ⟨z,hh,?_⟩
  intro y hy
  by_contra hn
  have he := bowl_gap (upper_shape hf) hz (fun i hi => neg_le_neg (hh.best i hi)) hy.mem
  have hp := mul_pos (mul_pos hf.pos W.pv) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
  linarith only [he,hp,hy.best z hz]

theorem floor_unique (hf : Control W f κ) : ∃! z, FloorAt W f z := by
  obtain ⟨z,hz,hg⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (separated W).le) (low_cont W hf.cont)
  have hh : FloorAt W f z := ⟨hz,fun _ hi => hg hi⟩
  refine ⟨z,hh,?_⟩
  intro y hy
  by_contra hn
  have he := bowl_gap (lower_shape hf) hz hh.best hy.mem
  have hp := mul_pos (mul_pos hf.pos (div_pos (pow_pos W.pv 2) (slack_pos W)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
  linarith only [he,hp,hy.best z hz]

theorem high_chord (hf : Control W f κ) (hz : z ∈ band W) :
    min (high W f (left W)) (high W f (right W)) ≤ high W f z := by
  have h := separated W
  let r := (z-left W)/(right W-left W)
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith [hz.2])⟩
  have he : blend r (left W) (right W) = z := by
    unfold blend
    linear_combination div_mul_cancel₀ (z-left W) (sub_pos.mpr h).ne'
  have hs := upper_shape hf _ (left_mem_Icc.mpr h.le) _ (right_mem_Icc.mpr h.le) r hr
  rw [he] at hs
  unfold blend at hs
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hf.pos W.pv).le hr.1)
    (sub_nonneg.mpr hr.2)) (sq_nonneg (left W-right W))
  linarith only [hs,hp,mul_le_mul_of_nonneg_left
    (min_le_left (high W f (left W)) (high W f (right W))) (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (min_le_right (high W f (left W)) (high W f (right W))) hr.1]
end Moment
