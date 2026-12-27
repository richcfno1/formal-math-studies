import Threshold
/-! At the critical point, the last day must carry mass and the optimal
dual vector is unique. The buyer can have genuine degrees of freedom. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

theorem price_end_pos (hb : 0 < b) (L : ℕ → ℕ → ℝ) (r : ℝ) : 0 < price b L r b := by
  rw [price_end]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hb)

theorem attainable_entry (l : Law b L) (hb : 0 < b) (hr : 0 ≤ r)
    (he : col b L r (price b L r) i = 1) : entry b L r b i ≤ b := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h : entry b L r b i * price b L r b ≤ col b L r (price b L r) i :=
    single_le_sum (fun j hj => mul_nonneg (entry_pos l hr (mem_days.mp hj) i)
      ((price_cover l hb r).pos j (mem_days.mp hj))) (mem_days.mpr le_rfl)
  rw [price_end, he, ← div_eq_mul_one_div, div_le_iff₀ hp, one_mul] at h
  exact h

theorem endpoint_mass (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) : 0 < x b := by
  have hy := complementary hx (price_cover l hb r) (hm.trans hc.2.symm)
  have hr := critical_gt hc
  have h₀ : 0 ≤ r := zero_le_one.trans hc.1
  let S := (range (b+1)).filter (fun i => 0 < x i)
  have hs : S.Nonempty := by
    by_contra he
    have ht : mass x (b+1) ≤ 0 := sum_nonpos fun i hi =>
      not_lt.mp fun hp => he ⟨i, mem_filter.mpr ⟨hi, hp⟩⟩
    exact zero_lt_one.not_ge (hm.ge.trans ht)
  let k := S.max' hs
  obtain ⟨hk, hxk⟩ := mem_filter.mp (max'_mem S hs)
  have hkb : k ≤ b := mem_days.mp hk
  rcases hkb.eq_or_lt with he | hlt
  · exact he ▸ hxk
  have hu : entry b L r b k ≤ b := attainable_entry l hb h₀ (hy.1 k hkb hxk)
  have hh := hy.2 b le_rfl (price_end_pos hb L r)
  have hv : row b L r x b - row b L r x k < (r-1) * ((b:ℝ)-k) * mass x (b+1) := by
    rw [row, row, ← sum_sub_distrib, mass, mul_sum]
    refine sum_lt_sum ?_ ⟨k, hk, ?_⟩
    · intro i hi
      rw [← sub_mul]
      rcases (hx.pos _ (mem_days.mp hi)).eq_or_lt with h | h
      · rw [← h, mul_zero, mul_zero]
      · have hik : i ≤ k := le_max' S i (mem_filter.mpr ⟨hi,h⟩)
        exact mul_le_mul_of_nonneg_right (entry_jump l h₀ hik hkb le_rfl) h.le
    · rw [← sub_mul, diag l hkb]
      exact mul_lt_mul_of_pos_right ((sub_nonpos.mpr hu).trans_lt
        (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (Nat.cast_lt.mpr hlt)))) hxk
  rw [hm, mul_one, hh] at hv
  have hf := hx.fits k hkb
  unfold rhs at *
  linarith only [hv,hf]

theorem room (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) (hi : i ≤ b) : mass x i < 1 := by
  have ht := endpoint_mass l hb hc hx hm
  rw [mass_succ] at hm
  exact (mass_mono hx hi (Nat.le_succ b)).trans_lt (by linarith only [hm,ht])

theorem strict_free (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) (hi : i ≤ b) :
    0 < free b L r x i := by
  cases i with
  | zero => simpa [free, prior, rhs] using (sub_pos.mpr (critical_gt hc))
  | succ i =>
    exact (mul_pos (sub_pos.mpr (critical_gt hc))
      (sub_pos.mpr (room l hb hc hx hm hi))).trans_le
        (free_step l hc.1 hi (fun j hj => hx.pos j (by omega)) (hx.fits i (by omega)))

theorem tight_mass (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) (hi : i ≤ b)
    (he : row b L r x i = rhs r i) : 0 < x i := by
  have hf := strict_free l hb hc hx hm hi
  rw [free, ← he, row_split l hi, add_sub_cancel_left] at hf
  exact pos_of_mul_pos_right hf (Nat.cast_nonneg b)

theorem dual_unique (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hy : Cover b L r y) (he : cost b r y = 1) (hi : i ≤ b) :
    y i = price b L r i := by
  obtain ⟨_, hx, hm⟩ := critical_wins l hb hc
  have ht := complementary hx hy (hm.trans he.symm)
  apply fixed_unique _ hi
  intro j hj
  refine (fixed_character l hb hj).mpr ⟨hy.pos j hj, hy.covers j hj, fun hp => ?_⟩
  exact ht.1 j hj (tight_mass l hb hc hx hm hj (ht.2 j hj hp))

end Ski
