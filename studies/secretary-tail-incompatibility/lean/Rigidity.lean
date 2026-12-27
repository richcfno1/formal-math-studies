import Coupling

/-! Quantitative rigidity at one cut. -/

noncomputable section
namespace Tail
open Finset Real

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r : ℝ}

def balance (b : Mask I) (j k : I) : Mask I where
  miss i := if i = j ∨ i = k then √(b.miss j * b.miss k) else b.miss i
  lo i := by split; exact sqrt_nonneg _; exact b.lo _
  hi i := by
    split
    · rw [sqrt_le_left zero_le_one,one_pow]
      exact (mul_le_of_le_one_right (b.lo _) (b.hi k)).trans (b.hi j)
    · exact b.hi _

omit [Fintype I] in
theorem prod_pair (b : Mask I) (f : ℝ → ℝ) {j k : I} (hn : j ≠ k) (R : Finset I)
    (hj : j ∈ R) (hk : k ∈ R) :
    (∏ i ∈ R, f ((balance b j k).miss i)) =
      (∏ i ∈ (R.erase j).erase k, f (b.miss i)) * f (√(b.miss j*b.miss k))^2 := by
  rw [← prod_erase_mul _ _ hj,← prod_erase_mul _ _ (mem_erase.mpr ⟨Ne.symm hn,hk⟩),
    mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [balance,(mem_erase.mp (mem_erase.mp hi).2).1,(mem_erase.mp hi).1]
  · simp [balance,pow_two]

theorem balance_none (b : Mask I) {j k : I} (hn : j ≠ k) :
    noneP (balance b j k) = noneP b := by
  have he := prod_pair b id hn univ (mem_univ _) (mem_univ _)
  simp only [id_eq,sq_sqrt (mul_nonneg (b.lo j) (b.lo k))] at he
  rw [noneP,he,noneP,← prod_erase_mul _ _ (mem_univ j),
    ← prod_erase_mul _ _ (mem_erase.mpr ⟨Ne.symm hn,mem_univ _⟩)]
  ring

def dispersion (b : Mask I) (j k : I) := b.miss j + b.miss k - 2*√(b.miss j*b.miss k)

omit [Fintype I] [DecidableEq I] in
theorem dispersion_sq (b : Mask I) (j k : I) :
    (b.miss j - b.miss k)^2 ≤ 4 * dispersion b j k := by
  have he : (b.miss j-b.miss k)^2 =
      dispersion b j k * (b.miss j + b.miss k + 2*√(b.miss j*b.miss k)) := by
    unfold dispersion
    linear_combination 4 * sq_sqrt (mul_nonneg (b.lo j) (b.lo k))
  have h₁ : 0 ≤ dispersion b j k := by
    unfold dispersion
    nlinarith [sq_nonneg (b.miss j-b.miss k),sq_sqrt (mul_nonneg (b.lo j) (b.lo k)),
      sqrt_nonneg (b.miss j*b.miss k),b.lo j,b.lo k]
  rw [he,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by unfold dispersion at h₁; linarith [b.hi j,b.hi k]) h₁

theorem point_gain (b : Mask I) {i j k : I} (hj : j ≠ i) (hk : k ≠ i) (hn : j ≠ k)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∏ l ∈ univ.erase i, ramp ((balance b j k).miss l) x) +
      noneP b * dispersion b j k * (x-x^2) ≤ ∏ l ∈ univ.erase i, ramp (b.miss l) x := by
  let R := ((univ.erase i).erase j).erase k
  have he : ramp (b.miss k) x * ramp (b.miss j) x =
      ramp (√(b.miss j*b.miss k)) x ^ 2 + dispersion b j k * (x-x^2) := by
    unfold ramp dispersion
    linear_combination -(1-x)^2 * sq_sqrt (mul_nonneg (b.lo j) (b.lo k))
  have h₀ : noneP b ≤ ∏ l ∈ R, ramp (b.miss l) x := by
    apply le_trans (prod_le_prod_of_subset_of_le_one₀ (subset_univ R)
      (fun i _ => b.lo i) (fun i _ _ => b.hi i))
    exact prod_le_prod₀ (fun i _ => b.lo i) fun i _ => ramp_ge hx (b.hi i)
  have h₁ : 0 ≤ dispersion b j k := by linarith [dispersion_sq b j k,sq_nonneg (b.miss j-b.miss k)]
  have h₂ : 0 ≤ x-x^2 := by nlinarith [hx.1,hx.2]
  rw [prod_pair b (fun y => ramp y x) hn _ (mem_erase.mpr ⟨hj,mem_univ _⟩)
      (mem_erase.mpr ⟨hk,mem_univ _⟩),
    ← prod_erase_mul _ (fun l => ramp (b.miss l) x) (mem_erase.mpr ⟨hj,mem_univ _⟩),
    ← prod_erase_mul _ (fun l => ramp (b.miss l) x)
      (mem_erase.mpr ⟨Ne.symm hn,mem_erase.mpr ⟨hk,mem_univ _⟩⟩),
    mul_assoc _ (ramp _ x),he,mul_add]
  exact add_le_add_right (by rw [← mul_assoc]; exact
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ h₁) h₂) _

theorem gain (b : Mask I) {i j k : I} (hj : j ≠ i) (hk : k ≠ i) (hn : j ≠ k) :
    avg (balance b j k) (share i) + noneP b * dispersion b j k / 6 ≤ avg b (share i) := by
  have he : (∫ x : ℝ in 0..1, noneP b * dispersion b j k * (x-x^2)) =
      noneP b * dispersion b j k / 6 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x => x^2)
      (continuous_id.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_id,integral_pow]
    norm_num
    ring
  rw [integral_share,integral_share,← he,← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by unfold ramp;fun_prop) _ _
    · exact Continuous.intervalIntegrable (by unfold ramp;fun_prop) _ _
    · exact fun _ hx => point_gain b hj hk hn hx
  · exact Continuous.intervalIntegrable (by unfold ramp;fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _


def defect (h b : Mask I) (n : ℕ) (r : ℝ) := reach h b - (1-noneP h)*flat n r

theorem one_coordinate (h b : Mask I) (i : I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    (1-h.miss i) * (avg b (share i) - flat n r) ≤ defect h b n r := by
  rw [defect,← mean_loss,← hit_label,mul_comm,← avg_mul]
  apply avg_mono
  intro A
  split
  · rename_i hi
    rw [loss,ite_eq_right (ne_empty_iff_nonempty.mpr ⟨i,hi⟩),mul_one]
    exact sub_le_sub (avg_mono b (score_ge hi)) le_rfl
  · rw [mul_zero]
    exact loss_nn b A hn hp hr hr' he

theorem exclusion (h b : Mask I) (i : I) (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    (1-h.miss i) * (noneP b * (1-b.miss i)/2) ≤ defect h b n r := by
  apply le_trans _ (one_coordinate h b i hn hp hr hr' he)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (h.hi _))
  linarith only [smooth b i hn hp hr hr' he]

theorem equalization (h b : Mask I) (i : I) {j k : I} (hj : j ≠ i) (hk : k ≠ i)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    (1-h.miss i) * (noneP b * (b.miss j - b.miss k)^2/24) ≤ defect h b n r := by
  apply le_trans _ (one_coordinate h b i hn hp hr hr' he)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (h.hi _))
  by_cases hne : j = k
  · subst k
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div]
    linarith only [smooth b i hn hp hr hr' he,
      mul_nonneg (none_bounds b).1 (sub_nonneg.mpr (b.hi i))]
  · have H := smooth (balance b j k) i hn hp hr hr' ((balance_none b hne).trans he)
    linarith only [H,gain b hj hk hne,mul_le_mul_of_nonneg_left
      (dispersion_sq b j k) (none_bounds b).1,
      mul_nonneg (none_bounds (balance b j k)).1 (sub_nonneg.mpr ((balance b j k).hi i))]

theorem both_labels (h : Mask I) {i j : I} (hi : i ≠ j) :
    avg h (fun A => if i ∈ A ∧ j ∈ A then 1 else 0) = (1-h.miss i)*(1-h.miss j) := by
  let f (k : I) : ℝ := if i = k ∨ j = k then 0 else 1
  have he (A : Finset I) : (if i ∈ A ∧ j ∈ A then (1:ℝ) else 0) =
      ∏ k, if k ∈ A then 1 else f k := by
    have hh (k : I) : (if k ∈ A then 1 else f k) = if (i = k ∨ j = k) → k ∈ A then 1 else 0 := by
      by_cases ha : k ∈ A <;> by_cases hb : i = k ∨ j = k <;> simp [ha,hb,f]
    simp_rw [hh]
    rw [prod_boole]
    have hp : i ∈ A ∧ j ∈ A ↔ ∀ k ∈ univ, (i = k ∨ j = k) → k ∈ A := by
      constructor
      · rintro ⟨h₁,h₂⟩ k _ (rfl|rfl) <;> assumption
      · exact fun h' => ⟨h' i (mem_univ _) (.inl rfl),h' j (mem_univ _) (.inr rfl)⟩
    simp [hp]
  simp_rw [he]
  rw [factor,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _
    (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩)]
  have hp : (∏ k ∈ (univ.erase i).erase j, ((1-h.miss k)*1+h.miss k*f k))=1 := by
    apply prod_eq_one
    intro k hk
    simp [f,Ne.symm (mem_erase.mp hk).1,Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1]
  rw [hp]
  simp [f,mul_comm]

theorem concentration (h b : Mask I) {i j : I} (hi : i ≠ j)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hr : 0 < r) (hr' : r ≤ 1) (he : noneP b = r^n) :
    ((1-h.miss i)*(1-h.miss j)) * (noneP b * (1-noneP b)/6) ≤ defect h b n r := by
  rw [defect,← mean_loss,← both_labels h hi,mul_comm,← avg_mul]
  apply avg_mono
  intro A
  split
  · rename_i h'
    have hsub : ({i,j} : Finset I) ⊆ A := by
      intro k hk
      rcases mem_insert.mp hk with h|h
      · exact h.symm ▸ h'.1
      · exact (mem_singleton.mp h).symm ▸ h'.2
    have hk : 2 ≤ A.card := by simpa [hi] using card_le_card hsub
    rw [loss,ite_eq_right (ne_empty_iff_nonempty.mpr ⟨i,h'.1⟩),mul_one]
    linarith only [two_response b hk hn hp hr hr' he]
  · rw [mul_zero]
    exact loss_nn b A hn hp hr hr' he

end Tail
