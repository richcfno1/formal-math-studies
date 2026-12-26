import Range

/-! Total population and an example where isolated pairs miss an interval. -/
open Finset
noncomputable section
namespace Patch
variable {I : Type*} [Fintype I]

def aggregate (b x : I → ℝ) := ∑ i, b i * x i

def price (H : Habitat I) (b : I → ℝ) (i : I) := b i / H.a i

theorem aggregate_score (H : Habitat I) (b x : I → ℝ) :
    score H (price H b) (price H b) x = aggregate b x - aggregate b H.k := by
  unfold score aggregate
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold price
  rw [← mul_sub,← mul_assoc,mul_div_cancel₀ _ (H.pa i).ne']
  rcases le_total (H.k i) (x i) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero,mul_sub]
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

theorem universal_increase (H : Habitat I) (b : I → ℝ) (hb : ∀ i, 0 < b i) :
    (∀ w x, Balanced w → Steady H w x → aggregate b H.k ≤ aggregate b x) ↔
    ∀ i j, H.k j < H.k i → b i / H.a i ≤ b j / H.a j := by
  have he (x : I → ℝ) : aggregate b H.k ≤ aggregate b x ↔
      0 ≤ score H (price H b) (price H b) x := by rw [aggregate_score,sub_nonneg]
  simp_rw [he]
  rw [response_cone]
  exact ⟨fun h i j hk => (h i j hk).1,fun h i j hk =>
    ⟨h i j hk,(mul_le_mul_of_nonneg_right (h i j hk) (H.pk j).le).trans
      (mul_le_mul_of_nonneg_left hk.le (div_pos (hb j) (H.pa j)).le)⟩⟩

theorem universal_decrease (H : Habitat I) (b : I → ℝ) (hb : ∀ i, 0 < b i) :
    (∀ w x, Balanced w → Steady H w x → aggregate b x ≤ aggregate b H.k) ↔
    ∀ i j, H.k j < H.k i → b j / (H.a j * H.k j) ≤ b i / (H.a i * H.k i) := by
  have he (x : I → ℝ) : aggregate b x ≤ aggregate b H.k ↔
      0 ≤ score H (-(price H b)) (-(price H b)) x := by
    rw [opposite,aggregate_score,neg_nonneg,sub_nonpos]
  simp_rw [he]
  rw [response_cone]
  simp only [Endpoints,Pi.neg_apply,neg_mul,neg_le_neg_iff,price]
  have hs (i j : I) :
      b j / (H.a j * H.k j) ≤ b i / (H.a i * H.k i) ↔
      b j / H.a j * H.k i ≤ b i / H.a i * H.k j := by
    rw [← div_div,← div_div,div_le_div_iff₀ (H.pk j) (H.pk i)]
  simp_rw [hs]
  constructor
  · exact fun h i j hk => (h i j hk).2
  · intro h i j hk
    exact ⟨le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hk.le (div_pos (hb j) (H.pa j)).le).trans
        (h i j hk)) (H.pk j),h i j hk⟩

def exampleHabitat : Habitat (Fin 3) where
  a := fun _ => 1
  k := fun i => if i = 0 then 3 else 2
  pa := by simp
  pk := by intro i;split <;> norm_num

def rewards (i : Fin 3) : ℝ := if i = 1 then 1 else 4

theorem gap_realized :
    ∃ w x, Full w ∧ Steady exampleHabitat w x ∧ x ≠ exampleHabitat.k ∧
      earned exampleHabitat rewards x / spent exampleHabitat (fun _ => 1) x = 2 := by
  apply realize_window (by intro i;unfold rewards;split <;> norm_num) (fun _ => zero_lt_one)
  exact ⟨⟨0,1,by norm_num [exampleHabitat],by norm_num [rewards]⟩,
    ⟨0,2,by norm_num [exampleHabitat],by norm_num [exampleHabitat,rewards]⟩⟩

theorem gap_misses_pairs (i j : Fin 3) (z : ℝ) (hz : 1 < z)
    (hk : z * exampleHabitat.k j < exampleHabitat.k i) :
    rewards j * z ≠ 2 := by
  have h1 : 2 ≤ exampleHabitat.k j := by
    simp only [exampleHabitat];split <;> norm_num
  have h2 : exampleHabitat.k i ≤ 3 := by
    simp only [exampleHabitat];split <;> norm_num
  have h3 := mul_le_mul_of_nonneg_left h1 (zero_lt_one.trans hz).le
  unfold rewards
  split <;> linarith
end Patch
