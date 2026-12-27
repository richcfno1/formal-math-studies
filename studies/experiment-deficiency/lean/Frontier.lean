import Faces

/-! Exact projection from the full rank vector to deficiency and collision probability. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} [NeZero n] {m : Fin n → ℝ} {d c : ℝ} {Y : Type} [Fintype Y]

def Feasible (n : ℕ) (d c : ℝ) : Prop :=
  0 ≤ d ∧ c ≤ u n + d ∧ ∃ k : ℕ, 0 < k ∧ k < n ∧
    d ≤ (n - k : ℕ) * u n ∧ score n k d ≤ c

def MinLoss (J : Fin n → Y → ℝ) (d : ℝ) : Prop :=
  (∃ q, Prob q ∧ loss J q = d) ∧ ∀ q, Prob q → d ≤ loss J q

theorem minLoss_iff (E : Experiment n Y) (d : ℝ) :
    MinLoss (joint E) d ↔ d = deficiency (profile E) := by
  obtain ⟨⟨q,hq,he⟩,hu⟩ := exact_simulator E
  constructor
  · rintro ⟨⟨r,hr,hr'⟩,hl⟩
    exact le_antisymm ((hl q hq).trans_eq he) ((hu r hr).trans_eq hr')
  · rintro rfl
    exact exact_simulator E

theorem cut_exists (hn : 2 ≤ n) (hm : Ranked m) :
    ∃ S, Prefix S ∧ Face S (deficiency m) m := by
  by_cases hz : above m = ∅
  · have he := flat_case hm.1 hz
    have hp : Prefix ({0} : Finset (Fin n)) := by
      refine ⟨singleton_nonempty _, ⟨⟨1,by omega⟩,by simp⟩, ?_⟩
      intro i j hij hj
      rw [mem_singleton.mp hj] at hij
      exact mem_singleton.mpr (le_antisymm hij (Fin.zero_le _))
    refine ⟨_,hp,hm,?_,fun i _ => (he i).ge,fun i _ => (he i).le⟩
    simp [deficiency,gain,he]
  have hne : (above m)ᶜ.Nonempty := by
    by_contra! h
    have hand (i : Fin n) (_ : i ∈ univ) : u n < m i := by
      by_contra hle
      have hx : i ∈ (above m)ᶜ := by simp [above,le_of_not_gt hle]
      simp [h] at hx
    have bad := sum_lt_sum_of_nonempty univ_nonempty hand
    rw [flat_sum,hm.1.2] at bad
    exact lt_irrefl _ bad
  refine ⟨above m, ⟨ne_empty_iff_nonempty.mp hz,hne,?_⟩,hm,(deficiency_sum m).symm,
    fun _ hi => (mem_filter.mp hi).2.le,?_⟩
  · intro i j hij hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_le (hm.2 hij)⟩
  · intro i hi
    exact le_of_not_gt fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem lower_frontier (E : Experiment n Y) :
    cost E energy ≤ u n + deficiency (profile E) := by
  have he := subset_bound (profile E) {0}
  rw [sum_singleton] at he
  linarith [collision_upper E]

theorem necessary (hn : 2 ≤ n) (E : Experiment n Y) :
    Feasible n (deficiency (profile E)) (cost E energy) := by
  obtain ⟨S,hs,hf⟩ := cut_exists hn (profile_ranked E)
  refine ⟨sum_nonneg fun i _ => le_max_right _ _, lower_frontier E, S.card,
    card_pos.mpr hs.1, ?_, ?_, ?_⟩
  · have h := card_pos.mpr hs.2.1
    rw [card_compl,Fintype.card_fin] at h
    omega
  · simpa [card_compl] using gain_cap hf.1.1 hf.2.1
  · rw [split_identity E hs hf.2.1]
    exact le_add_of_nonneg_right (variance_nonneg _ _)

theorem sufficient (h : Feasible n d c) :
    ∃ E : Experiment n (Option (Fin n) × Fin n), MinLoss (joint E) d ∧ cost E energy = c := by
  obtain ⟨hd,hc,k,hk,hkn,hu,he⟩ := h
  let j : Fin n := ⟨k,hkn⟩
  have hs : Prefix (Iio j) := by
    refine ⟨⟨0,mem_Iio.mpr (show (0 : Fin n).val < j.val by exact hk)⟩,
      ⟨j,by simp⟩, fun _ _ hij hj => mem_Iio.mpr (hij.trans_lt (mem_Iio.mp hj))⟩
  have hj : (Iio j).card = k := Fin.card_Iio j
  obtain ⟨m,hm,h1,h2⟩ := face_fill hs hd (by simpa [card_compl,hj] using hu)
    (by simpa [hj] using he) hc
  obtain ⟨E,hE,hec⟩ := (collision_range (m := m) c).mpr ⟨hm.1,h1,h2⟩
  exact ⟨E,(minLoss_iff E _).mpr (by rw [hE,face_value hm]),hec⟩

/-- No search over signal spaces, real matrices or simulators remains in the criterion. -/
theorem collision_frontier (hn : 2 ≤ n) (d c : ℝ) :
    (∃ (Y : Type) (_ : Fintype Y) (E : Experiment n Y),
      MinLoss (joint E) d ∧ cost E energy = c) ↔ Feasible n d c := by
  constructor
  · rintro ⟨Y,inst,E,hd,rfl⟩
    rw [(minLoss_iff E d).mp hd]
    exact necessary hn E
  · intro h
    obtain ⟨E,he,hc⟩ := sufficient h
    exact ⟨_,_,E,he,hc⟩

theorem sharp_face (E : Experiment n Y) {S : Finset (Fin n)} (hs : Prefix S)
    (he : gain (profile E) S = d) :
    cost E energy = score n S.card d ↔ ∀ y, 0 < E.w y → E.p y = ideal S d := by
  rw [split_identity E hs he, add_eq_left, variance_zero]

end
end RankRisk
