import Prices

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

def premium (p : ι → ℝ) (k : ℕ) (z : ℝ) :=
  (k:ℝ)*z + ∑ i, max (p i - z) 0

omit [DecidableEq ι] in
theorem majorant {S : Finset ι} {k : ℕ} (hs : S.card ≤ k) (p : ι → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ i ∈ S, p i ≤ premium p k z := by
  have hc : (S.card:ℝ) * z ≤ (k:ℝ) * z := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hz
  have hx := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => max (p i-z) 0)
    (Finset.subset_univ S) (fun _ _ _ => le_max_right ..)
  have he := Finset.sum_le_sum (s := S) (f := fun i => p i-z)
    (g := fun i => max (p i-z) 0) (fun _ _ => le_max_left ..)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at he
  unfold premium
  linarith only [hc,hx,he]

omit [Fintype ι] in
theorem exchange {p : ι → ℝ} {k : ℕ} {S : Finset ι}
    (hs : S.card ≤ k) (h : ∀ T : Finset ι, T.card ≤ k →
      ∑ i ∈ T, p i ≤ ∑ i ∈ S, p i) {i j : ι} (hi : i ∈ S) (hj : j ∉ S) : p j ≤ p i := by
  have h₁ : j ∉ S.erase i := fun he => hj (Finset.mem_erase.mp he).2
  have h₂ := h (insert j (S.erase i)) (by
    rw [Finset.card_insert_of_notMem h₁,Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i,hi⟩
    omega)
  rw [Finset.sum_insert h₁] at h₂
  linarith only [h₂,S.sum_erase_add p hi]

theorem threshold {p : ι → ℝ} (hp : 0 ≤ p) {k : ℕ} {S : Finset ι}
    (hs : S.card ≤ k) (h : ∀ T : Finset ι, T.card ≤ k →
      ∑ i ∈ T, p i ≤ ∑ i ∈ S, p i) :
    ∃ z : ℝ, 0 ≤ z ∧ (S.card:ℝ)*z = (k:ℝ)*z ∧
      (∀ i ∈ S, z ≤ p i) ∧ ∀ j ∉ S, p j ≤ z := by
  by_cases he : ∀ j ∉ S, p j ≤ 0
  · exact ⟨0, le_rfl,by simp,fun i _ => hp i,he⟩
  push Not at he
  obtain ⟨j,hj,hj'⟩ := he
  have heq : S.card = k := by
    by_contra hne
    have hh := h (insert j S) (by rw [Finset.card_insert_of_notMem hj]; omega)
    rw [Finset.sum_insert hj] at hh
    linarith
  obtain ⟨m,hm,hmax⟩ := (Finset.univ \ S).exists_max_image p ⟨j,by simp [hj]⟩
  exact ⟨p m,hp m,by rw [heq],fun _ hi => exchange hs h hi (Finset.mem_sdiff.mp hm).2,
    fun i hi => hmax i (by simp [hi])⟩

theorem tight {p : ι → ℝ} (hp : 0 ≤ p) (k : ℕ) :
    ∃ (S : Finset ι) (z : ℝ), S.card ≤ k ∧ 0 ≤ z ∧
      (∀ i ∈ S, z ≤ p i) ∧ (∀ j ∉ S, p j ≤ z) ∧
        premium p k z = ∑ i ∈ S, p i := by
  let B := (Finset.univ : Finset (Finset ι)).filter fun S => S.card ≤ k
  obtain ⟨S,hS,hmax⟩ := B.exists_max_image (fun S => ∑ i ∈ S, p i) ⟨∅,by simp [B]⟩
  have hs : S.card ≤ k := (Finset.mem_filter.mp hS).2
  obtain ⟨z,hz,hc,h₁,h₂⟩ := threshold hp hs (fun T h => hmax T (by simp [B,h]))
  refine ⟨S,z,hs,hz,h₁,h₂,?_⟩
  have he : ∑ i, max (p i - z) 0 = ∑ i ∈ S, (p i - z) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (f := fun i => max (p i-z) 0) (fun i _ hi => max_eq_right (sub_nonpos.mpr (h₂ i hi)))]
    exact Finset.sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (h₁ i hi))
  rw [premium,he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
  ring

omit [DecidableEq ι] in
theorem cutoff_sufficient {p : ι → ℝ} {S : Finset ι} {z : ℝ}
    (hz : 0 ≤ z) {k : ℕ} (hs : S.card ≤ k)
    (hl : ∀ i ∈ S, z ≤ p i) (hu : ∀ i ∉ S, p i ≤ z)
    (he : (S.card:ℝ)*z = (k:ℝ)*z) :
    S.card ≤ k ∧ ∀ T : Finset ι, T.card ≤ k → ∑ i ∈ T, p i ≤ ∑ i ∈ S, p i := by
  refine ⟨hs,?_⟩
  intro T hT
  refine (majorant hT p hz).trans ?_
  rw [premium,← Finset.sum_subset (Finset.subset_univ S)
    (f := fun i => max (p i-z) 0) (fun i _ hi => max_eq_right (sub_nonpos.mpr (hu i hi))),
    Finset.sum_congr (s₂ := S) (g := fun i => p i-z) rfl
      (fun i hi => max_eq_left (sub_nonneg.mpr (hl i hi))),
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,he]
  linarith

end Preview
