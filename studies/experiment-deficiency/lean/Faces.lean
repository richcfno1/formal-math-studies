import Split

/-! Within a fixed sign pattern, move all positive displacement to the first rank. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} [NeZero n] {m : Fin n → ℝ} {S : Finset (Fin n)} {d c : ℝ}

/-- A rank face allows ties on either side of the uniform cut. -/
def Face (S : Finset (Fin n)) (d : ℝ) (m : Fin n → ℝ) : Prop :=
  Ranked m ∧ gain m S = d ∧ (∀ i ∈ S, u n ≤ m i) ∧ (∀ i ∈ Sᶜ, m i ≤ u n)

omit [NeZero n] in
theorem face_value (h : Face S d m) : deficiency m = d := by
  have hi := h.2.2.1
  have ho := h.2.2.2
  rw [← h.2.1, deficiency, gain, ← S.sum_add_sum_compl]
  rw [sum_eq_zero (s := Sᶜ) (fun i he => max_eq_right (sub_nonpos.mpr (ho i he))), add_zero]
  exact sum_congr rfl fun i he => max_eq_left (sub_nonneg.mpr (hi i he))

theorem first_mem (hs : Prefix S) : (0 : Fin n) ∈ S := by
  obtain ⟨i,hi⟩ := hs.1
  exact hs.2.2 0 i (Fin.zero_le _) hi

theorem ideal_face (hs : Prefix S) (hd : 0 ≤ d) (hu : d ≤ Sᶜ.card * u n) :
    Face S d (ideal S d) := by
  refine ⟨ideal_ranked hs hd hu, ?_, ?_, ?_⟩
  · rw [gain_formula, (ideal_masses hs d).1]; ring
  · intro i hi
    simp only [ideal,ite_eq_left hi]
    exact le_add_of_nonneg_right (div_nonneg hd (part_pos hs).1.le)
  · intro i hi
    simp only [ideal,ite_eq_right (mem_compl.mp hi)]
    exact sub_le_self _ (div_nonneg hd (part_pos hs).2.le)

def spike (S : Finset (Fin n)) (d : ℝ) (i : Fin n) :=
  if i ∈ S then u n + (if i = 0 then d else 0) else u n - d / Sᶜ.card

theorem spike_face (hs : Prefix S) (hd : 0 ≤ d) (hu : d ≤ Sᶜ.card * u n) :
    Face S d (spike S d) := by
  have hh (i : Fin n) (hi : i ∈ S) : u n ≤ spike S d i := by
    simp only [spike,ite_eq_left hi]; split <;> linarith
  have hl (i : Fin n) (hi : i ∉ S) : spike S d i = ideal S d i := by simp [spike,ideal,hi]
  have he := ideal_face hs hd hu
  have hlow (i : Fin n) (hi : i ∈ Sᶜ) : spike S d i ≤ u n :=
    (hl i (mem_compl.mp hi)).trans_le (he.2.2.2 i hi)
  have hg : gain (spike S d) S = d := by
    calc
      _ = ∑ i ∈ S, if i = (0 : Fin n) then d else 0 := by
        exact sum_congr rfl fun i hi => by simp [spike,hi]
      _ = _ := by simp [first_mem hs]
  refine ⟨⟨⟨fun i => ?_, ?_⟩,fun i j hij => ?_⟩,hg,hh,hlow⟩
  · by_cases hi : i ∈ S
    · exact flat_pos.le.trans (hh i hi)
    · rw [hl i hi]; exact he.1.1.1 _
  · rw [← S.sum_add_sum_compl, sum_congr (s₁ := Sᶜ) rfl
        (fun i hi => hl i (mem_compl.mp hi)), (ideal_masses hs d).2]
    rw [gain_formula] at hg
    linarith [card_id S]
  · by_cases hj : j ∈ S
    · have hi := hs.2.2 i j hij hj
      by_cases hz : j = 0
      · have : i = j := le_antisymm hij (hz ▸ Fin.zero_le _)
        exact this ▸ le_rfl
      simpa [spike,hj,hz,hi] using hh i hi
    by_cases hi : i ∈ S
    · exact (hlow j (mem_compl.mpr hj)).trans (hh i hi)
    rw [hl i hi, hl j hj]
    exact he.1.2 hij

def blend (a b : Fin n → ℝ) (t : ℝ) (i : Fin n) := (1-t) * a i + t * b i

omit [NeZero n] in
theorem blend_face {a b : Fin n → ℝ} (ha : Face S d a) (hb : Face S d b)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : Face S d (blend a b t) := by
  have ht' := sub_nonneg.mpr hu
  refine ⟨⟨⟨fun i => add_nonneg (mul_nonneg ht' (ha.1.1.1 i)) (mul_nonneg ht (hb.1.1.1 i)),?_⟩,
    fun i j h => add_le_add (mul_le_mul_of_nonneg_left (ha.1.2 h) ht')
      (mul_le_mul_of_nonneg_left (hb.1.2 h) ht)⟩,?_,?_,?_⟩
  · simp only [blend,sum_add_distrib,← mul_sum,ha.1.1.2,hb.1.1.2]
    ring
  · have h1 := ha.2.1
    have h2 := hb.2.1
    rw [gain_formula] at h1 h2 ⊢
    simp only [blend,sum_add_distrib,← mul_sum]
    linear_combination (1-t) * h1 + t * h2
  · intro i hi
    unfold blend
    linarith [mul_le_mul_of_nonneg_left (ha.2.2.1 i hi) ht',
      mul_le_mul_of_nonneg_left (hb.2.2.1 i hi) ht]
  · intro i hi
    unfold blend
    linarith [mul_le_mul_of_nonneg_left (ha.2.2.2 i hi) ht',
      mul_le_mul_of_nonneg_left (hb.2.2.2 i hi) ht]

theorem face_fill (hs : Prefix S) (hd : 0 ≤ d) (hu : d ≤ Sᶜ.card * u n)
    (hc : score n S.card d ≤ c) (hmax : c ≤ u n + d) :
    ∃ m, Face S d m ∧ energy m ≤ c ∧ c ≤ m 0 := by
  have ha := ideal_face hs hd hu
  rcases le_total c (ideal S d 0) with h | h
  · exact ⟨_,ha, (energy_ideal hs d).trans_le hc,h⟩
  have hb := spike_face hs hd hu
  have he : spike S d 0 = u n + d := by simp [spike,first_mem hs]
  obtain ⟨t,ht,ht',he'⟩ := segment h (hmax.trans_eq he.symm)
  have hm := blend_face ha hb ht ht'
  exact ⟨_,hm,(energy_le hm.1).trans_eq he',he'.ge⟩

end
end RankRisk
