import Twist
import Classes
import Histogram

/-!
At a marked vertex a single additional chip records its price as a step
in the score difference, with the wrap from m to 1 handled separately.
-/

namespace Bundle
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {D D' : V → ℤ} {m t : ℤ}

def correction (m c z t : ℤ) : ℤ :=
  ((c-1+z)/m)*t + max 0 (t-c) - max 0 (t-((c-1+z)%m+1))

theorem score_update (hm : 1 ≤ m) (D : V → ℤ) (w : V) (z t : ℤ) :
    Score m (twist D w z) t = Score m D t + correction m (price m D w) z t := by
  let B := twist D w z
  have hne (i : V) (hi : i ≠ w) : B i = D i := by simp [B, twist, unitAt, hi]
  have he : B w = (price m D w - 1 + z) + m * quot m D w := by
    simp only [B, twist, Pi.add_apply, unitAt, ite_true, mul_one]
    linarith [decompose m D w]
  have hq : quota m B - quota m D = (price m D w - 1 + z) / m := by
    rw [quota, quota, add_sub_add_right_eq_sub, ← degree_sub, degree,
        sum_eq_single_of_mem w (mem_univ w)]
    · rw [Pi.sub_apply, quot, he, Int.add_mul_ediv_left _ _ (by omega), add_sub_cancel_right]
    · intro i _ hi
      simp [quot, hne i hi]
  have hs : shortfall (price m B) t - shortfall (price m D) t =
      max 0 (t - ((price m D w - 1 + z) % m + 1)) - max 0 (t - price m D w) := by
    rw [shortfall, shortfall, ← sum_sub_distrib, sum_eq_single_of_mem w (mem_univ w)]
    · rw [price, he, Int.add_mul_emod_self_left]
    · intro i _ hi
      simp [price, hne i hi]
  change Score m B t = _
  unfold Score correction
  rw [← hq]
  linarith

theorem step_cost {c : ℤ} (hc : 1 ≤ c ∧ c ≤ m) (ht : 1 ≤ t) (htm : t ≤ m) :
    correction m c 1 t = if c = m ∨ c < t then 1 else 0 := by
  unfold correction
  rw [sub_add_cancel]
  by_cases h : c = m
  · subst c
    rw [Int.ediv_self (by omega), Int.emod_self]
    simp
    omega
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

theorem step_separates {a b m : ℤ} (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m)
    (h : ∀ t : ℤ, 1 ≤ t → t ≤ m → correction m a 1 t = correction m b 1 t) : a = b := by
  have H (t : ℤ) (ht : 1 ≤ t) (htm : t ≤ m) :
      (a = m ∨ a < t) ↔ (b = m ∨ b < t) := by
    have he := h t ht htm
    rw [step_cost ha ht htm, step_cost hb ht htm] at he
    split_ifs at he <;> omega
  have := H 1 le_rfl (by omega)
  have := H a ha.1 ha.2
  have := H b hb.1 hb.2
  omega

omit [DecidableEq V] in
theorem negative_rank (hm : 1 ≤ m) (hd : degree D < 0) :
    rankValue m D = -1 := by
  obtain ⟨t,ht,_,hs⟩ := rankValue_spec hm D
  have hp : quota m D ≤ 0 := by
    have hmin : ∑ _ : V, (1 : ℤ) ≤ degree (price m D) :=
      sum_le_sum fun i _ => (price_range hm D i).1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hmin
    rw [degree_eq m D] at hd
    by_contra! h
    have := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ quota m D - 1 by omega)
    omega
  have := mul_nonpos_of_nonpos_of_nonneg hp ht
  have : 0 ≤ shortfall (price m D) t := sum_nonneg fun _ _ => le_max_left ..
  unfold Score at hs
  have := rankValue_min m D
  omega

omit [DecidableEq V] in
theorem high_rank (hm : 1 ≤ m)
    (hd : 2 * (Fintype.card V - 1 : ℤ) * (m - 1) - 2 < degree D) :
    rankValue m D = degree D - (Fintype.card V - 1) * (m-1) := by
  obtain ⟨t,ht,htm,hs⟩ := rankValue_spec hm D
  have htop := score_le_rankValue D (show 0 ≤ m by omega) le_rfl
  rw [score_top hm] at htop
  by_contra h
  have he := degree_gap m 0 t D
  unfold bound at he
  have hx : 0 ≤ surplus (price m D) t := sum_nonneg fun _ _ => le_max_left ..
  have hh : degree D - (Fintype.card V - 1) * (m-1) < rankValue m D := by omega
  have ha : 0 < (Fintype.card V - quota m D) * (m - t) := by linarith
  have hp : quota m D < Fintype.card V := by
    by_contra! h'
    exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
  have ht' : t < m := by
    by_contra! h'
    exact ha.not_ge (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
  have hpt : quota m D * t ≤ (Fintype.card V - 1) * (m-1) :=
    mul_le_mul (by omega) (by omega) ht (by
      have : Nonempty V := by
        by_contra! hempty
        simp [quota,degree] at hp
      have hn := Fintype.card_pos (α := V)
      omega)
  have : 0 ≤ shortfall (price m D) t := sum_nonneg fun _ _ => le_max_left ..
  unfold Score at hs
  linarith

/-- Two intervals of bundle twists, with offsets zero and one.
The rank comparisons are meaningful on a tree by rankValue_iff. -/
def SameSamples (m : ℤ) (w : V) (D D' : V → ℤ) : Prop :=
  ∀ z : ℤ, 0 ≤ z → z ≤ 1 → ∀ k : ℤ,
    0 ≤ degree D + (z + m*k) →
    degree D + (z + m*k) ≤ 2 * (Fintype.card V - 1 : ℤ) * (m-1) - 2 →
    rankValue m (twist D w (z + m*k)) = rankValue m (twist D' w (z + m*k))

omit [DecidableEq V] in
theorem score_rank_congr (hm : 1 ≤ m)
    (he : ∀ s : ℤ, 0 ≤ s → s ≤ m → Score m D s = Score m D' s) :
    rankValue m D = rankValue m D' := by
  obtain ⟨s,hs,hsm,hs'⟩ := rankValue_spec hm D
  obtain ⟨u,hu,hum,hu'⟩ := rankValue_spec hm D'
  have := score_le_rankValue D hu hum
  have := score_le_rankValue D' hs hsm
  rw [he s hs hsm] at hs'
  rw [← he u hu hum] at hu'
  omega

theorem offset_scores (hm : 1 ≤ m) (w : V) (hd : degree D = degree D')
    (h : SameSamples m w D D') {z : ℤ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ht : 0 ≤ t) (htm : t ≤ m) :
    Score m (twist D w z) t = Score m (twist D' w z) t := by
  apply scores_of_samples hm w _ _ ht htm
  · rw [degree_twist, degree_twist, hd]
  · rw [degree_twist]
    intro k _ _
    rw [twist_add, twist_add]
    by_cases hl : 0 ≤ degree D + (z + m*k)
    · by_cases hu : degree D + (z + m*k) ≤ 2 * (Fintype.card V - 1 : ℤ) * (m-1) - 2
      · exact h z hz hz' k hl hu
      · rw [high_rank hm (by rw [degree_twist]; omega),
          high_rank hm (D := twist D' w _) (by rw [degree_twist, ← hd]; omega),
          degree_twist, degree_twist, hd]
    · rw [negative_rank hm (by rw [degree_twist]; omega),
        negative_rank hm (D := twist D' w _) (by rw [degree_twist, ← hd]; omega)]

/-- Even the full rank sequence at one marked vertex contains precisely the
price histogram and the price of that vertex, at fixed degree. -/
theorem pointed_data (hm : 1 ≤ m) (w : V) (hd : degree D = degree D') :
    SameSamples m w D D' ↔
    (∀ s, frequency (price m D) s = frequency (price m D') s) ∧
    price m D w = price m D' w := by
  constructor
  · intro h
    have he (s : ℤ) (hs : 0 ≤ s) (hsm : s ≤ m) : Score m D s = Score m D' s := by
      simpa [twist, ← Pi.zero_def] using offset_scores hm w hd h (z := 0) le_rfl (by omega) hs hsm
    refine ⟨(scores_histogram hm hd).mp he, step_separates (price_range hm D w)
      (price_range hm D' w) ?_⟩
    intro s hs hsm
    have ha := offset_scores hm w hd h (z := 1) (by omega) le_rfl (by omega) hsm
    rw [score_update hm, score_update hm, he _ (by omega) hsm] at ha
    exact add_left_cancel ha
  · rintro ⟨hf,hp⟩ z _ _ k _ _
    apply score_rank_congr hm
    intro s hs hsm
    rw [score_update hm, score_update hm, (scores_histogram hm hd).mpr hf s hs hsm, hp]

theorem sample_complete (hm : 1 ≤ m) (w : V) (hd : degree D = degree D') :
    SameSamples m w D D' ↔
    ∀ z, rankValue m (twist D w z) = rankValue m (twist D' w z) := by
  constructor
  · intro h z
    obtain ⟨hf,hp⟩ := (pointed_data hm w hd).mp h
    apply score_rank_congr hm
    intro s hs hsm
    rw [score_update hm, score_update hm, (scores_histogram hm hd).mpr hf s hs hsm, hp]
  · exact fun h _ _ _ _ _ _ => h _

/-- A set of marked vertices determines all classes, at each known degree. -/
def Resolves (G : SimpleGraph V) (m : ℤ) (S : Set V) : Prop :=
  ∀ D D' : V → ℤ, degree D = degree D' → (∀ w ∈ S, SameSamples m w D D') →
    Equivalent G m D D'

theorem resolving_upper (hm : 1 ≤ m) (hG : G.IsTree) {S : Set V}
    (hS : (Sᶜ : Set V).Subsingleton) : Resolves G m S := by
  intro D D' hd hs
  refine (equivalent_iff hm hG).mpr ⟨hd,?_⟩
  have he (w : V) (hw : w ∈ S) := ((pointed_data hm w hd).mp (hs w hw)).2
  by_cases hall : ∀ w, w ∈ S
  · exact funext fun w => he w (hall w)
  push Not at hall
  obtain ⟨u,hu⟩ := hall
  let a : Prices V m (degree D) := ⟨_,D,rfl,rfl⟩
  let b : Prices V m (degree D) := ⟨_,D',hd.symm,rfl⟩
  have hab : a = b := by
    refine prices_ext hm u a b (fun i hi => he i ?_)
    by_contra h
    exact hi (hS h hu)
  exact congrArg Subtype.val hab

/-- A pair of missed vertices is indistinguishable even from all integer
twists at every marked vertex. A single chip witnesses the ambiguity. -/
theorem missed_pair (hm : 2 ≤ m) (hG : G.IsTree) {S : Set V} {i j : V}
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    degree (unitAt i) = degree (unitAt j) ∧
    (∀ w ∈ S, ∀ z, rankValue m (twist (unitAt i) w z) =
      rankValue m (twist (unitAt j) w z)) ∧
    ¬ Equivalent G m (unitAt i) (unitAt j) := by
  have hm' : 1 ≤ m := by omega
  refine ⟨by rw [degree_unit,degree_unit],?_,?_⟩
  · intro w hw z
    have hwi : w ≠ i := by rintro rfl; contradiction
    have hwj : w ≠ j := by rintro rfl; contradiction
    have hp : twist (unitAt i) w z ∘ Equiv.swap i j = twist (unitAt j) w z := by
      funext x
      have h₁ : Equiv.swap i j x = i ↔ x = j := by
        rw [← (Equiv.swap i j).eq_symm_apply]
        simp
      have h₂ : Equiv.swap i j x = w ↔ x = w := by
        rw [← (Equiv.swap i j).eq_symm_apply]
        simp [Equiv.swap_apply_of_ne_of_ne hwi hwj]
      simp [Function.comp,twist,unitAt,h₁,h₂]
    rw [← hp, permuted_rank hm']
  · intro h
    have he := congrFun ((equivalent_iff hm' hG).mp h).2 i
    simp [price,unitAt,hne,Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) (by omega : 1 < m)] at he

theorem resolving_iff (hm : 2 ≤ m) (hG : G.IsTree) (S : Set V) :
    Resolves G m S ↔ (Sᶜ : Set V).Subsingleton := by
  refine ⟨?_,resolving_upper (by omega) hG⟩
  intro h i hi j hj
  by_contra hne
  obtain ⟨hd,hs,hbad⟩ := missed_pair (S := S) hm hG hi hj hne
  exact hbad (h _ _ hd fun w hw => (sample_complete (by omega) w hd).mpr (hs w hw))

end Bundle
