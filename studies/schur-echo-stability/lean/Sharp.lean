import Perturb

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

theorem slope_continuous (hr : Caps R n) (ha : Fit m R n) (hw : Weights w)
    (hj : j < n) :
    ContinuousAt (fun t => response R w j (solve (move m w t) n)) 0 ∧
      response R w j (solve (move m w 0) n) = cost R w j := by
  obtain ⟨_,hq,hd⟩ := poly_ct (local_decode hr ha hw).1 j
  have he := inverse_prefix ha (inside hr (cap_box hr))
  have he' : agree j (solve (move m w 0) n) R := by
    rw [base]
    exact fun i hi => he i (by omega)
  obtain ⟨_,hq',hd'⟩ := model_agree he'
  constructor
  · have hp : D (solve (move m w 0) n) j ≠ 0 := by
      rw [hd']
      exact (cap_pos (prefix_caps hr hj.le)).ne'
    exact (form_ct w _ hq _ _).div hd hp
  · rw [response,hq',hd',cost]

theorem exact_slope (hr : Caps R n) (ha : Fit m R n) (he : 0 < ε)
    (hv : Admissible R (move m w ε) n) (hj : j < n) :
    (solve m n j - solve (move m w ε) n j) / ε =
      response R w j (solve (move m w ε) n) := by
  have heq := inverse_prefix ha (inside hr (cap_box hr)) j hj
  have hg := decode_positive hv.1 hv.2.1
  have hd := dpos (a := solve (move m w ε) n) (n := j) (fun i hi => hg.2 i (by omega))
  have hh : j+1 ≤ n := hj
  rw [heq,response,div_eq_div_iff he.ne' hd.ne']
  exact (directed (ε := ε) (w := w) (shorter ha hh) (shorter hg.1 hh)).trans (mul_comm _ _)

theorem joint_limit (hr : Caps R n) (ha : Fit m R n) (hw : Weights w) (hj : j < n) :
    Tendsto (fun t => (solve m n j - solve (move m w t) n j) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (cost R w j)) := by
  obtain ⟨hc,hg⟩ := slope_continuous hr ha hw hj
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  rw [← hg]
  exact (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto.congr'
    (((near_admissible hr ha hw).and ht).mono fun _ h => (exact_slope hr ha h.2 h.1 hj).symm)

theorem saturate (hr : Caps R n) (hw : Weights w) (l : ℕ → ℝ)
    (hl : ∀ j < n, l j < cost R w j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m v ε, Admissible R m n ∧ Admissible R v n ∧ 0 < ε ∧ ε < δ ∧
      Noise w m v n ε ∧ ∀ j < n, ε * l j < solve m n j - solve v n j := by
  obtain ⟨m,ha⟩ := realize R n
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ∈ range n,
      l j < (solve m n j - solve (move m w t) n j) / t := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact (joint_limit hr ha hw (mem_range.mp hj)).eventually (lt_mem_nhds (hl j (mem_range.mp hj)))
  obtain ⟨t,⟨⟨hv,hp⟩,hq⟩,hl'⟩ := (((near_admissible hr ha hw).and ht).and hu |>.and hall).exists
  refine ⟨m,move m w t,t,admitted hr ha (cap_box hr),hv,hp,hq,?_,?_⟩
  · intro i _
    simp only [move,add_sub_cancel_left,abs_of_nonneg (mul_nonneg hp.le (hw.2 i)),le_refl]
  · intro j hj
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp (hl' j (mem_range.mpr hj))

end Echo
