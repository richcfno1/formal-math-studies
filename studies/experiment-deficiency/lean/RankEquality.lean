import Phases

/-! Exact endpoint structure and a quantitative inverse estimate. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} [NeZero n] {k : ℕ} {d : ℝ} {Y : Type} [Fintype Y]

theorem profile_first (E : Experiment n Y) : u n ≤ profile E 0 := by
  have hm := profile_ranked E
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun i _ => (hm.2 (Fin.zero_le i)).trans_lt h)
  rw [hm.1.2,flat_sum] at hlt
  exact lt_irrefl _ hlt

theorem surplus (E : Experiment n Y) :
    deficiency (profile E) = profile E 0 - u n +
      ∑ i ∈ univ.erase (0 : Fin n), max (profile E i - u n) 0 := by
  rw [deficiency,← add_sum_erase _ _ (mem_univ (0 : Fin n)),
    max_eq_left (sub_nonneg.mpr (profile_first E))]

theorem ceiling_eq (E : Experiment n Y) :
    cost E energy = u n + deficiency (profile E) ↔
      (∀ y, 0 < E.w y → ∀ i, E.p y i = 0 ∨ E.p y i = E.p y 0) ∧
      (∀ i, i ≠ 0 → profile E i ≤ u n) := by
  rw [← collision_upper_eq, surplus]
  have hv : 0 ≤ ∑ i ∈ univ.erase (0 : Fin n), max (profile E i - u n) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  constructor
  · intro he
    have hz : ∑ i ∈ univ.erase (0 : Fin n), max (profile E i - u n) 0 = 0 := by
      linarith [collision_upper E]
    refine ⟨by linarith,fun i hi => ?_⟩
    have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp hz i
      (mem_erase.mpr ⟨hi,mem_univ _⟩)
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq ht)
  · rintro ⟨he,h⟩
    rw [sum_eq_zero (s := univ.erase (0 : Fin n)) (fun i hi =>
      max_eq_right (sub_nonpos.mpr (h i (mem_erase.mp hi).1)))]
    linarith

theorem inverse_bound (hn : 2 ≤ n) (E : Experiment n Y)
    (he : MinLoss (joint E) d) (hk : Phase n d k) :
    ∃ S, Prefix S ∧ Face S d (profile E) ∧
      cost E energy - score n k d =
        (score n S.card d - score n k d) + variance E (ideal S d) ∧
      0 ≤ score n S.card d - score n k d ∧
      variance E (ideal S d) ≤ cost E energy - score n k d := by
  rw [minLoss_iff] at he
  subst d
  obtain ⟨S,hs,hf⟩ := cut_exists hn (profile_ranked E)
  have hj : Admissible n (deficiency (profile E)) S.card := by
    have hh := card_pos.mpr hs.2.1
    rw [card_compl,Fintype.card_fin] at hh
    exact ⟨card_pos.mpr hs.1, by omega, by simpa [card_compl] using gain_cap hf.1.1 hf.2.1⟩
  refine ⟨S,hs,hf,?_,sub_nonneg.mpr (phase_min hk hj),?_⟩
  · rw [split_identity E hs hf.2.1]; ring
  · rw [split_identity E hs hf.2.1]; linarith [phase_min hk hj]

theorem floor_eq (hn : 2 ≤ n) (E : Experiment n Y)
    (he : MinLoss (joint E) d) (hk : Phase n d k) :
    cost E energy = score n k d ↔ ∃ S, Prefix S ∧ Face S d (profile E) ∧
      score n S.card d = score n k d ∧ ∀ y, 0 < E.w y → E.p y = ideal S d := by
  constructor
  · obtain ⟨S,hs,hf,hd,h0,hv⟩ := inverse_bound hn E he hk
    intro h
    have hz := variance_nonneg E (ideal S d)
    refine ⟨S,hs,hf,by linarith,(variance_zero E _).mp ?_⟩
    linarith
  · rintro ⟨S,hs,hf,heq,h⟩
    exact ((sharp_face E hs hf.2.1).mpr h).trans heq

/-- Every phase interval is nonempty, including the last point. -/
theorem phase_nonempty (hd : 0 ≤ d) (hk : Phase n d k) : score n k d ≤ u n + d := by
  let j : Fin n := ⟨k,hk.1.2.1⟩
  have hs : Prefix (Iio j) := by
    refine ⟨⟨0,mem_Iio.mpr (show (0 : Fin n).val < j.val from hk.1.1)⟩,
      ⟨j,by simp⟩, fun _ _ hij hj => mem_Iio.mpr (hij.trans_lt (mem_Iio.mp hj))⟩
  have hj : (Iio j).card = k := Fin.card_Iio j
  have h := ideal_face hs hd (by simpa [card_compl,hj] using hk.1.2.2)
  have hc := energy_le h.1
  have h1 := subset_bound (ideal (Iio j) d) {0}
  rw [sum_singleton,face_value h] at h1
  rw [energy_ideal hs,hj] at hc
  linarith

end
end RankRisk
