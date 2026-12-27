import Local

/-! Sharp two-sided control of the sale probability below any internal cut. -/
open Filter
open scoped Topology
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}

def multiplier (b : ℝ) (r : ℕ → ℝ) (k : ℕ) :=
  1 + b*scale b r (k+1) / coeff b r k

theorem prefix_range (hb : Mix b) (hf : Feasible n V r w) (h : Guarantees n V b r w R)
    (hk : k < n) :
    0 ≤ leakage (k+1) b r w R ∧
    leakage (k+1) b r w R ≤ multiplier b r k * leakage n b r w R := by
  have hr := hf.1
  have he (i) (hi : i < n) : R ≤ side b r w (i+1) :=
    guarantee_side hr (hf.2.1.symm ▸ h) hi
  refine ⟨leakage_nonneg hb hr (Nat.succ_pos _) (fun i hi => he i (hi.trans_le hk)),?_⟩
  have hp : 0 < coeff b r k := charge_pos hb hr k
  have h₁ := slack_control hb hr he hk
  have h₂ : b*scale b r (k+1)*(side b r w (k+1)-R) ≤
      b*scale b r (k+1)/coeff b r k * leakage n b r w R := by
    have h' := mul_le_mul_of_nonneg_left h₁
      (div_pos (mul_pos hb.1 (scale_pos hb hr (k+1))) hp).le
    change _ / coeff b r k * (coeff b r k * _) ≤ _ at h'
    rwa [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h'
  have h₃ : (∑ i ∈ range (k+1), charge b r w R i) ≤ leakage n b r w R := by
    apply le_trans (b := ∑ i ∈ range n, charge b r w R i)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i hi _ =>
        mul_nonneg (charge_pos hb hr i).le (sub_nonneg.mpr (he i (mem_range.mp hi))))
    have ht : R ≤ side b r w n := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le k).trans_lt hk).ne'
      exact he j (Nat.lt_succ_self _)
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos hb.1 (scale_pos hb hr n)).le
      (sub_nonneg.mpr ht))
  rw [multiplier,add_mul,one_mul,add_comm (leakage n b r w R)]
  exact add_le_add h₂ h₃

def spike (k : ℕ) (t : ℝ) (i : ℕ) := if i = k+1 then t else 0

theorem spike_budget (hk : k < n) (t : ℝ) :
    budget n b r (spike k t) =
      (coeff b r k + if n = k+1 then b*scale b r n else 0)*t := by
  unfold budget
  rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
  · by_cases h : n = k+1
    · simp [spike,h,add_mul,add_comm]
    simp [spike,h]
  intro i _ hi
  simp [spike,hi]

theorem spike_direction (hb : Mix b) (hr : Ladder r) (hk : k < n) :
    ∃ t, Direction n b r (spike k t) ∧
      (coeff b r k + if n = k+1 then b*scale b r n else 0)*t = scale b r n - (1-b) := by
  let c := coeff b r k + if n = k+1 then b*scale b r n else 0
  have hc : 0 < c := add_pos_of_pos_of_nonneg (charge_pos hb hr k) (by
    split
    · exact (mul_pos hb.1 (scale_pos hb hr n)).le
    exact le_rfl)
  let t := (scale b r n-(1-b))/c
  have he : c*t = scale b r n-(1-b) := mul_div_cancel₀ _ hc.ne'
  refine ⟨t, ⟨?_, by rw [spike_budget hk]; exact he⟩, he⟩
  intro i _
  unfold spike
  split
  · exact (div_pos (denom_pos hb (scale_ge hb hr _)) hc).le
  exact le_rfl

theorem upper_exact (hb : Mix b) (hr : Ladder r) (hk : k+1 < n) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 ≤ δ →
      let R := value b (scale b r n) - δ
      ∃ w, Feasible n (price r n) r w ∧ Guarantees n (price r n) b r w R ∧
        leakage (k+1) b r w R = multiplier b r k * leakage n b r w R := by
  have hn := (Nat.zero_le _).trans_lt hk
  obtain ⟨t,hy,ht⟩ := spike_direction hb hr ((Nat.lt_succ_self k).trans hk)
  simp only [hk.ne',↓reduceIte,add_zero] at ht
  filter_upwards [profile_realization hb hr hn hy] with δ hδ
  intro hd R
  obtain ⟨w,hf,hg,he⟩ := hδ hd
  refine ⟨w,hf,hg,?_⟩
  unfold R
  rw [leakage_profile hn he,leakage_profile (Nat.succ_pos k) (fun i hi => he i (hi.trans hk)),
    hy.2,spike_budget (Nat.lt_succ_self k),multiplier,← ht]
  simp only [Nat.succ_eq_add_one,↓reduceIte]
  have hp : 0 < coeff b r k := charge_pos hb hr k
  field_simp

theorem lower_exact (hb : Mix b) (hr : Ladder r) (hk : k+1 < n) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 ≤ δ →
      let R := value b (scale b r n) - δ
      ∃ w, Feasible n (price r n) r w ∧ Guarantees n (price r n) b r w R ∧
        leakage (k+1) b r w R = 0 := by
  have hn := (Nat.zero_le _).trans_lt hk
  obtain ⟨t,hy,_⟩ := spike_direction hb hr hk
  filter_upwards [profile_realization hb hr hn hy] with δ hδ
  intro hd R
  obtain ⟨w,hf,hg,he⟩ := hδ hd
  refine ⟨w,hf,hg,?_⟩
  unfold R
  rw [leakage_profile (Nat.succ_pos k) (fun i hi => he i (hi.trans hk))]
  have hz : budget (k+1) b r (spike (k+1) t) = 0 := by
    unfold budget
    rw [sum_eq_zero]
    · simp [spike]
    intro i hi
    have h := mem_range.mp hi
    simp [spike,h.ne]
  rw [hz,mul_zero]

end Menu
