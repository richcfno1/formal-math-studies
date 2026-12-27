import Threshold
import Rectangles

/-!
Exact degree accounting. The gap above the rectangle minimum is the sum
of a loss of area, unused rank and the total excess above a price cutoff.
-/

open Finset
namespace Bundle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : V → ℤ} {m r t p : ℤ}

def surplus (c : V → ℤ) (t : ℤ) : ℤ := ∑ i, max 0 (c i - t)

theorem split_price (c : V → ℤ) (t : ℤ) :
    degree c = Fintype.card V * t + surplus c t - shortfall c t := by
  have he : ∑ _i : V, t = (Fintype.card V : ℤ) * t := by simp
  unfold degree surplus shortfall
  rw [← he, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by omega

theorem surplus_zero {c : V → ℤ} : surplus c t = 0 ↔ ∀ i, c i ≤ t := by
  constructor
  · intro h i
    have hi : max 0 (c i - t) ≤ surplus c t :=
      single_le_sum (f := fun j => max 0 (c j - t)) (fun _ _ => le_max_left ..) (mem_univ i)
    omega
  · intro h
    exact sum_eq_zero fun i _ => max_eq_left (sub_nonpos.mpr (h i))

theorem degree_gap (m r t : ℤ) (D : V → ℤ) :
    degree D - bound (Fintype.card V) m r =
    (gain (Fintype.card V) m r - (Fintype.card V - quota m D) * (m-t)) +
    (Score m D t - (r+1)) + surplus (price m D) t := by
  rw [degree_eq m D, split_price (price m D) t]
  unfold bound Score
  ring

theorem score_top (hm : 1 ≤ m) (D : V → ℤ) :
    Score m D m = degree D - (Fintype.card V - 1) * (m - 1) + 1 := by
  have h := degree_gap m 0 m D
  rw [sub_self, mul_zero, (surplus_zero.mpr (fun i => (price_range hm D i).2))] at h
  unfold bound at h
  linarith

theorem score_area (htm : t ≤ m) (hp : 1 ≤ quota m D) (ht : 1 ≤ t)
    (hs : r + 1 ≤ Score m D t) :
    (Fintype.card V - quota m D) * (m - t) ≤ gain (Fintype.card V) m r := by
  by_cases hn : quota m D ≤ Fintype.card V
  · have h0 : 0 ≤ shortfall (price m D) t := sum_nonneg fun _ _ => le_max_left ..
    unfold Score at hs
    exact le_gain ⟨hp, hn, ht, htm, by omega⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)).trans (gain_nonneg ..)

variable [DecidableEq V] [Nonempty V]

theorem free_lower (hm : 1 ≤ m) (hr : 0 ≤ r) (h : FreeRank m D r) :
    bound (Fintype.card V) m r ≤ degree D := by
  obtain ⟨t,ht,htm,hs⟩ := (threshold hm hr).mp h
  have ha := score_area htm (quota_pos hm hr h) ht hs
  have hx : 0 ≤ surplus (price m D) t := sum_nonneg fun _ _ => le_max_left ..
  linarith [degree_gap m r t D]

theorem universal_lower (hm : 1 ≤ m) (hr : 0 ≤ r) (h : RankGE G m D r) :
    bound (Fintype.card V) m r ≤ degree D :=
  free_lower hm hr (free_of_rank hm h)

/-- Rigidity of the threshold and of every coordinate in the special range. -/
theorem sharp_prices (hm : 1 ≤ m) (hr : 0 ≤ r) (h : FreeRank m D r)
    (hd : degree D = bound (Fintype.card V) m r) (hg : 0 < gain (Fintype.card V) m r) :
    ∃ t, Fits (Fintype.card V) m r (quota m D) t ∧
      (Fintype.card V - quota m D) * (m-t) = gain (Fintype.card V) m r ∧
      (∀ i, price m D i ≤ t) ∧ Score m D t = r+1 := by
  obtain ⟨t,ht,htm,hs⟩ := (threshold hm hr).mp h
  have hp := quota_pos hm hr h
  have ha := score_area htm hp ht hs
  have hx : 0 ≤ surplus (price m D) t := sum_nonneg fun _ _ => le_max_left ..
  have he := degree_gap m r t D
  rw [hd] at he
  have hex : (Fintype.card V - quota m D) * (m-t) = gain (Fintype.card V) m r := by omega
  have hn : quota m D ≤ Fintype.card V := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (sub_nonneg.mpr htm)
    omega
  have h0 : 0 ≤ shortfall (price m D) t := sum_nonneg fun _ _ => le_max_left ..
  have hp' : r+1 ≤ quota m D * t := by unfold Score at hs; omega
  exact ⟨t, ⟨hp,hn,ht,htm,hp'⟩, hex, surplus_zero.mp (by omega), by omega⟩

omit [Nonempty V] in
theorem put_price (hm : 1 ≤ m) (w : V) (p : ℤ) (c : V → ℤ)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ m) :
    ∃ D, price m D = c ∧ quota m D = p := by
  let q := fun i => (p-1) * unitAt w i
  let D := fun i => (c i - 1) + m * q i
  have ha (i : V) : (c i - 1) % m = c i - 1 :=
    Int.emod_eq_of_lt (by have := hc i; omega) (by have := hc i; omega)
  have hp : price m D = c := by
    funext i
    simp [D, price, ha i]
  have hq : quot m D = q := by
    funext i
    have hh := decompose m D i
    rw [hp] at hh
    change c i - 1 + m * q i = _ at hh
    exact mul_left_cancel₀ (by omega : m ≠ 0) (by linarith)
  refine ⟨D,hp,?_⟩
  rw [quota, hq, degree_scale, degree_unit]
  omega

/-- Every vector of total defect pt−r−1 gives a genuine minimum class. -/
theorem realize (hm : 1 ≤ m) (hf : Fits (Fintype.card V) m r p t)
    (he : (Fintype.card V - p) * (m-t) = gain (Fintype.card V) m r)
    (c : V → ℤ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ t)
    (hs : shortfall c t = p*t-(r+1)) :
    ∃ D, FreeRank m D r ∧ degree D = bound (Fintype.card V) m r ∧ price m D = c := by
  obtain ⟨_,_,ht,htm,_⟩ := hf
  obtain ⟨D,hc',hq⟩ := put_price hm (Classical.arbitrary V) p c
    (fun i => ⟨(hc i).1, (hc i).2.trans htm⟩)
  have hs' : Score m D t = r + 1 := by
    rw [Score, hq, hc', hs]
    omega
  refine ⟨D,free_of_score hm ht htm hs'.ge, ?_,hc'⟩
  have h := degree_gap m r t D
  rw [hq, he, hs', hc', surplus_zero.mpr (fun i => (hc i).2)] at h
  omega

theorem attain (hm : 1 ≤ m) (hr : 0 ≤ r) :
    ∃ D : V → ℤ, FreeRank m D r ∧ degree D = bound (Fintype.card V) m r := by
  let w := Classical.arbitrary V
  by_cases hg : 0 < gain (Fintype.card V) m r
  · obtain ⟨p,t,hf,he⟩ := gain_spec hg
    let h := p*t-(r+1)
    have h0 : 0 ≤ h := sub_nonneg.mpr hf.2.2.2.2
    have ht : h < t := (small_defect hr hg hf he).2
    let c := fun i => t - h * unitAt w i
    have hc : ∀ i, 1 ≤ c i ∧ c i ≤ t := by
      intro i
      simp only [c, unitAt]
      split <;> simp <;> omega
    have hs : shortfall c t = h := by
      have h' : shortfall c t = degree (fun i => h * unitAt w i) := by
        apply sum_congr rfl
        intro i _
        have := mul_nonneg h0 (unit_eff w i)
        dsimp [c]
        omega
      rw [h', degree_scale, degree_unit, mul_one]
    obtain ⟨D,hD,hd,_⟩ := realize hm hf he c hc hs
    exact ⟨D,hD,hd⟩
  · let D := fun i => bound (Fintype.card V) m r * unitAt w i
    have hd : degree D = bound (Fintype.card V) m r := by
      rw [degree_scale, degree_unit, mul_one]
    refine ⟨D,free_of_score hm hm le_rfl ?_,hd⟩
    rw [score_top hm, hd, bound]
    omega

theorem tree_gonality (hm : 1 ≤ m) (hr : 0 ≤ r) (hG : G.IsTree) :
    Gonality G m r (bound (Fintype.card V) m r) := by
  obtain ⟨D,h,hd⟩ := attain (V := V) hm hr
  exact ⟨⟨D,rank_of_free hm hG h,hd⟩, fun _ => universal_lower hm hr⟩

end Bundle
