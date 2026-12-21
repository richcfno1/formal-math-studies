import Window

/-! # Averaging the cut and combining two finite entropy bounds -/

namespace BlockBound
noncomputable section

def cutCost (hi : Bool) (f h r : ℝ) : ℝ :=
  (1-survival r) * (0.1887219*f) +
    survival r * ((if hi then 1-h else h) + (18*r+0.0114))

def lowFlag (hi : Bool) : ℝ := if hi then 0 else 1

def highFlag (hi : Bool) : ℝ := if hi then 1 else 0

def localBounds (hi : Bool) (c f h r : ℝ) : Prop :=
  0 ≤ c ∧ f ≤ 1 ∧ 0 ≤ r ∧
    if hi then 23/24 ≤ f ∧ 1-h ≤ 16*c ∧ r ≤ 32*c
    else 0 ≤ f ∧ f ≤ 2*c/0.0056 ∧ max (0.1887219*f) h ≤ 358*c+0.000023

theorem cut_bounds {hi : Bool} {c f h r : ℝ} (hl : localBounds hi c f h r) :
    lowFlag hi ≤ 1-f+(2/0.0056)*c ∧ (23/24)*highFlag hi ≤ f ∧
    cutCost hi f h r ≤ 816*c+0.064023*lowFlag hi+0.0114*highFlag hi := by
  obtain ⟨hc,hf,hr,hd⟩ := hl
  have hp : 0 ≤ survival r := le_min zero_le_one (by positivity)
  have hq : 0 ≤ 1-survival r := sub_nonneg.mpr (min_le_left _ _)
  cases hi <;> simp only [cutCost, lowFlag, highFlag, Bool.false_eq_true, ite_false, ite_true] at *
  · obtain ⟨hp',hf',hm⟩ := hd
    refine ⟨?_, by linarith, ?_⟩
    · rw [div_mul_eq_mul_div]
      linarith
    have h1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm) hq
    have h2 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hm) hp
    linarith only [h1,h2,low_piece hr,hc]
  obtain ⟨hz,hh,hr'⟩ := hd
  refine ⟨add_nonneg (sub_nonneg.mpr hf) (by positivity), by linarith, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (show 0.1887219*f ≤ 0.189 by linarith) hq
  have h2 := mul_le_mul_of_nonneg_left hh hp
  linarith only [h1,h2,high_piece hr,hr',mul_nonneg hq hc]

/-- The means may include one zero coordinate for the constant column.
The two entropy bounds and the local estimates are explicit inputs. -/
theorem aggregate_rate {I : Type} [Fintype I] [Nonempty I] (hi : I → Bool)
    (c f h r : I → ℝ) (hl : ∀ i, localBounds (hi i) (c i) (f i) (h i) (r i))
    (X η : ℝ) (hη : 0 ≤ η)
    (hind : X ≤ (1-mean f)*(0.1887219*mean f-mean c+η))
    (hpair : X ≤ (1-mean f)*(mean (fun i => cutCost (hi i) (f i) (h i) (r i))+η)) :
    X-η < 0.04714999 := by
  have hp := fun i => cut_bounds (hl i)
  have hs : 0 ≤ mean c := mean_nonnegative fun i => (hl i).1
  have he : mean f ≤ 1 :=
    (mean_le (g := fun _ => 1) fun i => (hl i).2.1).trans (mean_const 1).le
  have hn : 0 ≤ mean f := by
    apply mean_nonnegative
    intro i
    apply (show 0 ≤ 23/24 * highFlag (hi i) from ?_).trans (hp i).2.1
    unfold highFlag
    split <;> norm_num
  have hlo := mean_le fun i => (hp i).1
  have hhi := mean_le fun i => (hp i).2.1
  have hb := mean_le fun i => (hp i).2.2
  simp only [mean_plus,mean_minus,mean_const,mean_scale] at hlo hhi hb
  rw [div_mul_eq_mul_div] at hlo
  rw [mul_comm] at hhi
  apply gap_certificate he hs _ hlo hhi
  · linarith only [hpair,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he),mul_nonneg hn hη]
  linarith only [hind,mul_nonneg hn hη]

end
end BlockBound
