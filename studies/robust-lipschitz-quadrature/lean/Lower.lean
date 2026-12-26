import Recovery

/-! Exact indistinguishability, unboundedness and the necessity of nonlinearity. -/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {g : Data n} {D : Finset (ZMod n)}
  {s e : ℕ} {η R : ℝ} {A : Decoder n} {f : Signal n}

omit [NeZero n] in
theorem split_mask (hd : D.card ≤ 2*s+e) :
    ∃ E B C : Finset (ZMod n), E.card ≤ e ∧ B.card ≤ s ∧ C.card ≤ s ∧ D ⊆ E ∪ B ∪ C := by
  obtain ⟨E,hE,hE'⟩ := exists_subset_card_eq (min_le_left D.card e)
  obtain ⟨B,hB,hB'⟩ := exists_subset_card_eq (min_le_left (D \ E).card s)
  refine ⟨E,B,(D \ E) \ B,by omega,by omega,?_,?_⟩
  · rw [card_sdiff_of_subset hB]
    rw [card_sdiff_of_subset hE] at *
    omega
  · intro i hi
    by_cases he : i ∈ E
    · exact mem_union_left _ (mem_union_left _ he)
    by_cases hb : i ∈ B
    · exact mem_union_left _ (mem_union_right _ hb)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi, he⟩, hb⟩)

theorem twins (hA : Guarantee g s e η A R) (hη : 0 ≤ η) (hd : D.card ≤ 2*s+e)
    (hf : Model g f) (h0 : ∀ i ∉ D, f i 0 = η) : area g f ≤ R := by
  obtain ⟨E, B, C, hE, hB, hC, hcov⟩ := split_mask hd
  let y (i : ZMod n) := if i ∈ B then -f i 0 else if i ∈ D then f i 0 else 0
  have hr : Reads s η E y f := by
    refine ⟨B, hB, ?_⟩
    intro i hi
    have hb : i ∉ B := fun h => hi (mem_union_right _ h)
    by_cases hd' : i ∈ D
    · simpa [y, hb, hd'] using hη
    simp [y, hb, hd', h0 _ hd', abs_of_nonneg hη]
  have hr' : Reads s η E y (-f) := by
    refine ⟨C, hC, ?_⟩
    intro i hi
    by_cases hb : i ∈ B
    · simpa [y, hb] using hη
    have hd' : i ∉ D := by
      intro h
      have hc := hcov h
      simp only [mem_union] at hc hi
      tauto
    simp [y, hb, hd', h0 _ hd', abs_of_nonneg hη]
  have h₁ := (abs_le.mp (hA E hE y f hf hr)).2
  have h₂ := (abs_le.mp (hA E hE y (-f) (model_neg hf) hr')).1
  rw [area_neg] at h₂
  linarith

theorem risk_lower (hg : Mesh g) (hη : 0 ≤ η) (hd : 2*s+e < n)
    (hA : Guarantee g s e η A R) : radius g s e η ≤ R := by
  obtain ⟨D,hc,he⟩ := worst_witness g (2*s+e)
  have hD := proper hd hc
  have hf := roof_model hg hD
  have h := twins hA hη hc (model_raise hf η) (by
    intro i hi
    simp [raise, roof_zero hg hD hi])
  rw [area_raise hg hf] at h
  unfold radius
  linarith only [h, he, roof_area hg hD]

theorem no_finite (hg : Mesh g) (hη : 0 ≤ η) (hd : n ≤ 2*s+e) :
    ¬ Guarantee g s e η A R := by
  intro hA
  have h := twins hA hη (D := univ) (by rwa [card_univ, ZMod.card])
    (model_constant g (R+1)) (by simp)
  rw [area_constant hg] at h
  linarith

theorem fixed_minimax (hg : Mesh g) (hη : 0 ≤ η) (hd : 2*s+e < n) :
    IsLeast {r | ∃ A, Guarantee g s e η A r} (radius g s e η) := by
  refine ⟨⟨_, recover_upper hg hd η⟩, ?_⟩
  rintro r ⟨A,hA⟩
  exact risk_lower hg hη hd hA

theorem no_affine (hg : Mesh g) (hη : 0 ≤ η) (hs : 0 < s)
    (w : Data n) (b : ℝ) (hAff : ∀ y, A ∅ y = b + ∑ i, w i * y i) :
    ¬ Guarantee g s e η A R := by
  intro hA
  have hw (j : ZMod n) : w j = 0 := by
    by_contra hj
    let y (i : ZMod n) := if i = j then (R+1-b) / w j else 0
    have h : Reads s η ∅ y (fun _ _ => 0) := by
      refine ⟨{j}, by rw [card_singleton]; exact hs, ?_⟩
      intro i hi
      have hn : i ≠ j := by simpa using hi
      simpa [y, hn] using hη
    have he := (abs_le.mp (hA ∅ (by simp) y _ (model_constant _ 0) h)).1
    rw [area_constant hg, hAff] at he
    simp only [y, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_div_cancel₀ _ hj] at he
    linarith
  have h : Reads (n := n) s η ∅ (fun _ => R+1+b) (fun _ _ => R+1+b) :=
    ⟨∅, by simp, fun _ _ => by simpa using hη⟩
  have he := (abs_le.mp (hA ∅ (by simp) _ _ (model_constant _ _) h)).2
  rw [area_constant hg, hAff] at he
  simp only [hw, zero_mul, sum_const_zero, add_zero] at he
  linarith

end Robust
