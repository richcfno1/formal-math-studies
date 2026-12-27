import Inversion

/-!
# The optimal one-sided constants

Invert a centered spike. A single direction realizes both extremal
coefficients at two different coordinates in the limit.
-/
open Finset Filter
open scoped Topology
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {d u : ℕ} {x : Data n} {i : ZMod n}

omit [NeZero n] in
theorem undo_injective (hu : Undo n (d+1) u) {a b : ℕ} (ha : a < n) (hb : b < n)
    (he : (a:ZMod n) * (↑(d+1 : ℕ)) = b * (↑(d+1 : ℕ) : ZMod n)) : a = b := by
  have h := congrArg (fun y : ZMod n => y * u) he
  change (a:ZMod n) * (↑(d+1 : ℕ)) * u = b * (↑(d+1 : ℕ)) * (u:ZMod n) at h
  rw [mul_right_comm, mul_right_comm (b:ZMod n), mul_assoc, mul_assoc (b:ZMod n),
    hu.2, mul_one, mul_one] at h
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

theorem spike (hp : 0 < d) (hd : d < n) (hu : Undo n (d+1) u) :
    ∃ x : Data n, ∑ j, x j = 0 ∧ x 0 = u ∧ x 1 = (u:ℝ)-n ∧
      ∀ j, window x j (d+1) = 1 - (if j = 1 then (n:ℝ) else 0) := by
  let y (j : ZMod n) : ℝ := 1 - (if j = 1 then (n:ℝ) else 0)
  have hsum : ∑ j, y j = 0 := by
    simp [y, sum_sub_distrib, ZMod.card]
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro he
    have h := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using he)
    have := Nat.eq_one_of_dvd_one h
    omega
  have hpos : 0 < u := by
    by_contra! h
    have := hu.2
    rw [show u = 0 by omega, Nat.cast_zero, zero_mul] at this
    exact h1 this.symm
  refine ⟨stride y (d+1) u, by rw [stride_sum, hsum, mul_zero], ?_, ?_,
    fun j => window_stride hu hsum j⟩
  · have h (j : ℕ) (hj : j ∈ range u) : y (0 + (j : ZMod n) * (↑(d+1 : ℕ))) = 1 := by
      have hn : (j : ZMod n) * (↑(d+1 : ℕ)) ≠ 1 := by
        intro he
        exact (mem_range.mp hj).ne (undo_injective hu ((mem_range.mp hj).trans hu.1)
          hu.1 (he.trans hu.2.symm))
      simp only [y, zero_add, ite_eq_right hn, sub_zero]
    unfold stride
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul, mul_one]
  · let U := (range u).image fun j : ℕ => (1 : ZMod n) + j * (↑(d+1 : ℕ) : ZMod n)
    have hc : U.card = u := by
      unfold U
      rw [card_image_of_injOn (stride_inj hu 1), card_range]
    have hm : (1 : ZMod n) ∈ U :=
      mem_image.mpr ⟨0,mem_range.mpr hpos,by simp⟩
    have he : stride y (d+1) u 1 = ∑ j ∈ U, y j := (sum_image (stride_inj hu 1)).symm
    rw [he]
    simp [y, sum_sub_distrib, hm, hc]

theorem slope_scale {k : ZMod n} (hp : 0 < d) (hd : d < n)
    (hx : ∑ j, x j = 0) (hi : Leads x d i) {C K : ℝ}
    (h : K * slope x d i < C * x k) :
    ∃ g : Data n, Mesh g ∧ K*(worst g d - best n d) < C * dev g k := by
  have hc : Continuous (fun t : ℝ => K * (slope x d i + t * residual x i d)) :=
    continuous_const.mul (continuous_const.add (continuous_id'.mul continuous_const))
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), K * (slope x d i + t * residual x i d) < C * x k :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht', h₁, h₂⟩ := (ht.and ((hl.and (ray_law hx hp hd hi)).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨hm, he⟩ := h₂ ht'.le
  refine ⟨trial x t, hm, ?_⟩
  rw [he, add_sub_cancel_left, dev, trial, add_sub_cancel_left]
  linarith only [mul_lt_mul_of_pos_left h₁ ht']

theorem optimal_coefficients (hp : 0 < d) (hd : d < n) (hu : Undo n (d+1) u)
    (A B : ℝ) :
    (∀ g : Data n, Mesh g → ∀ i,
      -B*(worst g d - best n d) ≤ 2*d*(1/(n:ℝ))*dev g i ∧
      2*d*(1/(n:ℝ))*dev g i ≤ A*(worst g d - best n d)) ↔
      (u:ℝ) ≤ A ∧ (n:ℝ)-u ≤ B := by
  constructor
  · intro hall
    obtain ⟨v, hv, hv₀, hv₁, hw⟩ := spike hp hd hu
    obtain ⟨j, hj⟩ := pick_leader v d
    let P : ℝ := 2*d*(1/(n:ℝ))
    have hP : 0 < P := by unfold P; have := npos n; positivity
    have hn : (0 : ZMod n) ≠ 1 := by
      intro he
      have hh := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using he.symm)
      have := Nat.eq_one_of_dvd_one hh
      omega
    have hs : slope v d j = P := by
      have hz := hj.1 0
      rw [slope,hw,ite_eq_right hn,sub_zero,mul_one] at hz
      refine le_antisymm ?_ hz
      unfold slope
      rw [hw]
      exact mul_le_of_le_one_right hP.le (sub_le_self _ (by split <;> positivity))
    constructor
    · by_contra! h
      obtain ⟨g,hg,hg'⟩ := slope_scale (k:=0) hp hd hv hj (C:=P) (K:=A)
        (by rw [hs,hv₀,mul_comm P]; exact mul_lt_mul_of_pos_right h hP)
      exact hg'.not_ge (hall g hg 0).2
    · by_contra! h
      obtain ⟨g,hg,hg'⟩ := slope_scale (k:=1) hp hd hv hj (C:=-P) (K:=B)
        (by rw [hs,hv₁]; linarith only [mul_lt_mul_of_pos_right h hP])
      unfold P at hg'
      linarith only [hg',(hall g hg 1).1]
  · rintro ⟨ha,hb⟩ g hg i
    have hs := sharp_sided hg hd hu i
    have hc := sub_nonneg.mpr (best_le hg hd)
    exact ⟨(mul_le_mul_of_nonneg_right (neg_le_neg hb) hc).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right ha hc)⟩

theorem failure_of_linear (hp : 0 < d) (hd : d < n) (h : ¬(d+1).Coprime n)
    (K : ℝ) :
    ∃ g : Data n, Mesh g ∧ K*(worst g d - best n d) < dev g 0 := by
  obtain ⟨v,hv,hr,hv0⟩ := resonant_direction h
  obtain ⟨j,hj⟩ := pick_leader v d
  simpa only [one_mul] using slope_scale (k:=0) hp hd hv hj (C:=1) (K:=K)
    (by rw [(slope_kernel hv hp hj).mpr hr,hv0]; norm_num)

end Robust
