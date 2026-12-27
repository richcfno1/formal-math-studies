import Witness

/-! Complete graphs detect every violation of the weak dual tests. -/
open Finset Filter Topology
noncomputable section
namespace Patch
variable {I : Type*} [Fintype I] {H : Habitat I} {p d x : I → ℝ} {w : I → I → ℝ}

theorem score_cont (H : Habitat I) (p d : I → ℝ) {W : ℝ → I → I → ℝ}
    {D : Set ℝ} (hb : ∀ t ∈ D, Balanced (W t)) (hc : ∀ i j, ContinuousOn (fun t => W t i j) D) :
    ContinuousOn (fun t => score H p d (state H (W t))) D := by
  unfold score
  apply continuousOn_finsetSum
  intro i _
  have h := state_cont H hb hc i
  exact continuousOn_const.mul ((continuousOn_const.mul ((h.sub continuousOn_const).sup
    continuousOn_const)).sub (continuousOn_const.mul ((continuousOn_const.sub h).sup
    continuousOn_const)))

theorem perturb (hw : Reversible w) (hx : Steady H w x) (h : score H p d x < 0) :
    ∃ v y, Full v ∧ Steady H v y ∧ score H p d y < 0 := by
  have hc := score_cont H p d (W := pad w) (D := Set.Ici 0)
    (fun _ ht => balanced_of_rev (pad_rev hw ht))
    (fun _ _ => continuousOn_const.add continuousOn_id)
  have he : pad w 0 = w := by funext i j; simp [pad]
  have he' : state H w = x := steady_unique (balanced_of_rev hw)
    (state_spec H (balanced_of_rev hw)) hx
  have ht : Tendsto (fun t => score H p d (state H (pad w t))) (𝓝[>] 0)
      (𝓝 (score H p d x)) := by
    have h0 := hc 0 (show (0:ℝ) ∈ Set.Ici 0 by simp)
    unfold ContinuousWithinAt at h0
    simp only [he,he'] at h0
    exact h0.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  obtain ⟨t,hs,hp⟩ := ((ht.eventually_lt_const h).and self_mem_nhdsWithin).exists
  exact ⟨_,_,pad_full hw hp,state_spec H (balanced_of_rev (pad_rev hw (le_of_lt hp))),hs⟩

theorem obstruction (h : ¬Endpoints H p d) :
    ∃ v y, Full v ∧ Steady H v y ∧ score H p d y < 0 := by
  obtain ⟨_,_,_,hz,hk,hp⟩ := failed_pair h
  obtain ⟨w,x,hw,hx,_,_,c,hc,he⟩ := pair_witness hz hk
  exact perturb hw hx (by rw [he];exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hp))

theorem complete_cone (H : Habitat I) (p d : I → ℝ) :
    (∀ w x, Full w → Steady H w x → 0 ≤ score H p d x) ↔ Endpoints H p d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨w,x,hw,hx,hs⟩ := obstruction hn
    exact hs.not_ge (h w x hw hx)
  · exact fun he _ _ hw hx => lower_bound he (balanced_of_rev hw.1) hx

theorem response_cone (H : Habitat I) (p d : I → ℝ) :
    (∀ w x, Balanced w → Steady H w x → 0 ≤ score H p d x) ↔ Endpoints H p d :=
  ⟨fun h => (complete_cone H p d).mp (fun w x hw => h w x (balanced_of_rev hw.1)),
    fun he _ _ => lower_bound he⟩

theorem strict_cone (H : Habitat I) (p d : I → ℝ) :
    (∀ w x, Balanced w → Steady H w x → x ≠ H.k → 0 < score H p d x) ↔
    Endpoints H p d ∧ AvoidsZero H p d := by
  constructor
  · intro h
    constructor
    · apply (response_cone H p d).mp
      intro w x hw hx
      by_cases he : x = H.k
      · simp [he,score]
      · exact (h w x hw hx he).le
    · intro i j hk hz
      obtain ⟨z,hl,hu⟩ := exists_between ((one_lt_div (H.pk j)).mpr hk)
      obtain ⟨w,x,hw,hx,hm,_,c,_,he⟩ := pair_witness hl ((lt_div_iff₀ (H.pk j)).mp hu)
      have hp := h w x (balanced_of_rev hw) hx hm
      simp [he,hz.1,hz.2] at hp
  · rintro ⟨he,ha⟩ _ _ hw hx hm
    exact positive he ha hw hx hm

theorem opposite (H : Habitat I) (p d x : I → ℝ) :
    score H (-p) (-d) x = -score H p d x := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  ring

theorem interpolate {v : I → I → ℝ} {y : I → ℝ} (hw : Full w) (hx : Steady H w x)
    (hv : Full v) (hy : Steady H v y) {r : ℝ}
    (h1 : score H p d x ≤ r) (h2 : r ≤ score H p d y) :
    ∃ u z, Full u ∧ Steady H u z ∧ score H p d z = r := by
  have hc := score_cont H p d (W := segment w v) (D := Set.Icc 0 1)
    (fun _ ht => balanced_of_rev (segment_full hw hv ht).1)
    (fun _ _ => ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const))
  have a : segment w v 0 = w := by funext i j; simp [segment]
  have b : segment w v 1 = v := by funext i j; simp [segment]
  have h0 : state H w = x := steady_unique (balanced_of_rev hw.1)
    (state_spec H (balanced_of_rev hw.1)) hx
  have h1' : state H v = y := steady_unique (balanced_of_rev hv.1)
    (state_spec H (balanced_of_rev hv.1)) hy
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc (show r ∈ _ from
    ⟨by rw [a,h0];exact h1,by rw [b,h1'];exact h2⟩)
  exact ⟨_,_,segment_full hw hv ht,state_spec H (balanced_of_rev (segment_full hw hv ht).1),he⟩
end Patch
