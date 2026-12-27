import Edges

/-! Sliding a single endpoint realizes the whole fixed-skew interval. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {z κ y : ℝ} {f : ℝ → ℝ}

def tSlide (W : Window) (z r : ℝ) := (r-W.a-z)*W.v/(W.a*r-W.v)

def path (W : Window) (f : ℝ → ℝ) (z r : ℝ) :=
  let t := tSlide W z r
  (W.v+r*t)/((W.a+t)*(W.a+r))*f (-W.a) +
    (W.a*r-W.v)/((W.a+t)*(r-t))*f t + (W.v-W.a*t)/((W.a+r)*(r-t))*f r

theorem path_value (W : Window) (z r : ℝ) (hr : 0 < r) (hv : W.v < W.a*r) (f : ℝ → ℝ) :
    path W f z r = low (narrow W r hr hv) f z := by
  unfold low
  rw [lobatto_value]
  rfl

theorem path_limits (hz : z ∈ band W) (hn : z ≠ left W) (f : ℝ → ℝ) :
    path W f z (q W z) = high W f z ∧ path W f z W.b = low W f z := by
  have hv := strict_pair hz hn
  let B := narrow W (q W z) (pq_sign W z).2 hv
  have he : right B = z := narrow_edge W z hv
  constructor
  · rw [path_value W z _ (pq_sign W z).2 hv]
    change low B f z = high B f z
    rw [← he,close_right]
  · exact path_value W z W.b W.pb W.room f

theorem path_cont (hz : z ∈ band W) (hn : z ≠ left W)
    (hf : ContinuousOn f (Icc (-W.a) W.b)) :
    ContinuousOn (path W f z) (Icc (q W z) W.b) := by
  let s := Icc (q W z) W.b
  have hp (r) (h : r ∈ s) := (pq_sign W z).2.trans_le h.1
  have hv (r) (h : r ∈ s) := (strict_pair hz hn).trans_le
    (mul_le_mul_of_nonneg_left h.1 W.pa.le)
  have hb (r) (h : r ∈ s) : tSlide W z r ∈ Ioo (-W.a) r :=
    mid_in (narrow_band hz (hp r h) (hv r h) h.1)
  have ht : ContinuousOn (tSlide W z) s :=
    ((continuousOn_id.sub continuousOn_const).sub continuousOn_const |>.mul
      continuousOn_const).div ((continuousOn_const.mul continuousOn_id).sub
      continuousOn_const) (fun r h => (sub_pos.mpr (hv r h)).ne')
  have hf' : ContinuousOn f s :=
    hf.mono (Icc_subset_Icc (by linarith [W.pa,(pq_sign W z).2]) le_rfl)
  have hm := hf.comp ht (fun r h => ⟨(hb r h).1.le,(hb r h).2.le.trans h.2⟩)
  have ha (r) (h : r ∈ s) : W.a+tSlide W z r ≠ 0 := by linarith [(hb r h).1]
  have hc (r) (h : r ∈ s) := (add_pos W.pa (hp r h)).ne'
  have hd (r) (h : r ∈ s) := (sub_pos.mpr (hb r h).2).ne'
  have h1 : ContinuousOn (fun r => W.a + tSlide W z r) s := continuousOn_const.add ht
  have h2 : ContinuousOn (fun r => W.a + r) s := continuousOn_const.add continuousOn_id
  have h3 : ContinuousOn (fun r => r - tSlide W z r) s := continuousOn_id.sub ht
  have h4 : ContinuousOn (fun r => W.v+r*tSlide W z r) s :=
    continuousOn_const.add (continuousOn_id.mul ht)
  have h5 : ContinuousOn (fun r => W.a*r-W.v) s :=
    (continuousOn_const.mul continuousOn_id).sub continuousOn_const
  have h6 : ContinuousOn (fun r => W.v-W.a*tSlide W z r) s :=
    continuousOn_const.sub (continuousOn_const.mul ht)
  exact (((h4.div (h1.mul h2) (fun r h => mul_ne_zero (ha r h) (hc r h))).mul
    continuousOn_const).add ((h5.div (h1.mul h3) (fun r h =>
    mul_ne_zero (ha r h) (hd r h))).mul hm)).add
    ((h6.div (h2.mul h3) (fun r h => mul_ne_zero (hc r h) (hd r h))).mul hf')

theorem size_gauss (W : Window) (z : ℝ) : size (gauss W z) = 2 := Fintype.card_bool

theorem size_lobatto (W : Window) (z : ℝ) : size (lobatto W z) = 3 := by
  change Fintype.card (Option Bool) = 3
  simp

theorem three_witness (hz : z ∈ band W) (hf : Control W f κ)
    (hy : y ∈ Icc (low W f z) (high W f z)) :
    ∃ M, Slice W z M ∧ size M ≤ 3 ∧ avg M f = y := by
  by_cases hn : z = left W
  · subst z
    rw [close_left] at hy
    exact ⟨_,lobatto_slice hz,(size_lobatto _ _).le,hy.1.antisymm hy.2⟩
  obtain ⟨h1,h2⟩ := path_limits hz hn f
  have hq := ((band_pairs W z).mp hz).2
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hq (path_cont hz hn hf.cont)
    (show y ∈ Icc _ _ from by rw [h1,h2];exact hy)
  have hp := (pq_sign W z).2.trans_le hr.1
  have hv := (strict_pair hz hn).trans_le (mul_le_mul_of_nonneg_left hr.1 W.pa.le)
  exact ⟨_,extend_slice hp hv hr.2 (lobatto_slice (narrow_band hz hp hv hr.1)),
    (size_lobatto _ _).le,(path_value W z r hp hv f).symm.trans he⟩

theorem slice_range (hz : z ∈ band W) (hf : Control W f κ) (y : ℝ) :
    (∃ M, Slice W z M ∧ size M ≤ 3 ∧ avg M f = y) ↔ y ∈ Icc (low W f z) (high W f z) := by
  constructor
  · rintro ⟨M,h,_,rfl⟩
    exact slice_bounds hf h
  · exact three_witness hz hf
end Moment
