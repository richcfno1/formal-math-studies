import Optimal

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

variable {z e t : ℝ}

theorem response_endpoints (hn : 0 < n) (hL : 0 ≤ L)
    (hx : Rule L U m x a) (ht : 0 ≤ t) :
    0 ≤ response x a t L ∧ response x a t U ≤ 0 := by
  have hU := ((hL.trans_lt (hx.left ⟨0, hn⟩)).trans (hx.right ⟨0, hn⟩)).le
  constructor
  · exact mul_nonneg (add_nonneg ht hL) (sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (mul_pos (sub_pos.mpr (hx.left i)) (hx.mass i)).le)
  · exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg ht hU) (sum_nonpos fun i _ =>
      div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx.right i).le) (hx.mass i).le))

theorem signed_rule (hn : 0 < n) (hx : Rule L U m x a) (s t : ℝ) :
    (∃ y b : Fin n → ℝ, Rule L U (low m (budget s t)) y b) ↔
      s * response x a t L < 1 ∧ s * response x a t U < 1 := by
  have hLU := (hx.left ⟨0, hn⟩).trans (hx.right ⟨0, hn⟩)
  have h₁ := rank_test (lower_gram hx) hx.mono.injective
    (fun i => mul_pos (sub_pos.mpr (hx.left i)) (hx.mass i)) (low_rank L s t m)
  have h₂ := rank_test (upper_gram hx) hx.mono.injective
    (fun i => mul_pos (sub_pos.mpr (hx.right i)) (hx.mass i)) (high_rank U (-s) t m)
  have hflip : high m (budget (-s) t) = low m (budget s t) := by
    ext
    unfold low high budget
    ring
  have hsign : kernel x (fun i => (U - x i) * a i) t =
      -kernel x (fun i => (x i - U) * a i) t := by
    rw [kernel, kernel, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_sub (x i) U, neg_mul, div_neg_eq_neg_div]
  rw [hflip, hsign, neg_mul, neg_mul_neg, mul_assoc] at h₂
  rw [mul_assoc] at h₁
  unfold response
  rw [← h₁, ← h₂]
  exact ⟨fun ⟨_, _, h⟩ => rule_pd h, fun ⟨hl, hu⟩ => quadrature hn hLU hl hu⟩

theorem scalar_window {A B R : ℝ} (hA : 0 ≤ A) (hB : B ≤ 0) :
    R ≠ 0 ∧ R⁻¹ * A < 1 ∧ R⁻¹ * B < 1 ↔ R < B ∨ A < R := by
  rcases lt_trichotomy R 0 with hr | hr | hr
  · have hb : R⁻¹ * B < 1 ↔ R < B := by
      rw [inv_mul_eq_div, div_lt_iff_of_neg hr, one_mul]
    have ha := (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.le) hA).trans_lt zero_lt_one
    simp [hr.ne, hb, ha, (hr.le.trans hA).not_gt]
  · subst R
    simp [hA.not_gt, hB.not_gt]
  · have ha : R⁻¹ * A < 1 ↔ A < R := by
      rw [inv_mul_eq_div, div_lt_iff₀ hr, one_mul]
    have hb := (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) hB).trans_lt zero_lt_one
    simp [hr.ne', ha, hb, (hB.trans hr.le).not_gt]

theorem signed_target (hn : 0 < n) (hL : 0 ≤ L) (hx : Rule L U m x a)
    (ht : 0 ≤ t) (hz : ∀ i, x i ≠ z) :
    (∃ (s : ℝ) (y b : Fin n → ℝ), |s| = e ∧ Rule L U (low m (budget s t)) y b ∧
      ∃ i, y i = z) ↔
      (response x a t z < response x a t U ∨ response x a t L < response x a t z) ∧
      e = |(response x a t z)⁻¹| := by
  obtain ⟨hA, hB⟩ := response_endpoints hn hL hx ht
  rw [← scalar_window hA hB, ← signed_rule hn hx]
  constructor
  · rintro ⟨s, y, b, hs, hy, hi⟩
    have heq := (det_lower_zero hy z).mpr hi
    rw [secular hx hz, mul_assoc, ← response, mul_eq_zero] at heq
    have hnz : (momentMatrix n (lower z m)).det ≠ 0 :=
      fun h => (det_lower_zero hx z |>.mp h).elim fun i hi' => hz i hi'
    have hone := (sub_eq_zero.mp (heq.resolve_left hnz)).symm
    have hnz' : response x a t z ≠ 0 := right_ne_zero_of_mul_eq_one hone
    have he : s = (response x a t z)⁻¹ := by
      apply mul_right_cancel₀ hnz'
      rw [hone, inv_mul_cancel₀ hnz']
    subst s
    exact ⟨⟨hnz', y, b, hy⟩, hs.symm⟩
  · rintro ⟨⟨h, y, b, hy⟩, rfl⟩
    refine ⟨_, y, b, rfl, hy, (det_lower_zero hy z).mp ?_⟩
    rw [secular hx hz, mul_assoc, ← response, inv_mul_cancel₀ h, sub_self, mul_zero]

/-- Global classification of attained weighted uniform minima. There is
no assumption that a full uncertainty box is feasible. -/
theorem attainment (hn : 0 < n) (hL : 0 ≤ L) (hx : Rule L U m x a)
    (ht : 0 ≤ t) (hz : ∀ i, x i ≠ z) :
    Best n L U m (fun k => t^k) z e ↔
      (response x a t z < response x a t U ∨ response x a t L < response x a t z) ∧
      e = |(response x a t z)⁻¹| := by
  have hd : ∀ k, k < 2*n → 0 ≤ t^k := fun k _ => pow_nonneg ht k
  have hd' : ∃ k, k < 2*n ∧ 0 < t^k := ⟨0, by omega, by simp⟩
  rw [← signed_target hn hL hx ht hz]
  constructor
  · intro h
    obtain ⟨p, y, b, i, hp, hy, rfl⟩ := h.2.1
    have hc := (best_iff_corner hL hd hd' h.1 hy hp i).mp h
    rcases hc with hc | hc
    · refine ⟨e, y, b, abs_of_nonneg h.1, { hy with exactness := ?_ }, i, rfl⟩
      exact fun k hk => (hc k hk).symm.trans (hy.exactness k hk)
    · refine ⟨-e, y, b, (abs_neg e).trans (abs_of_nonneg h.1),
        { hy with exactness := ?_ }, i, rfl⟩
      intro k hk
      rw [← hy.exactness k hk, hc k hk]
      unfold high low scaled budget
      ring
  · rintro ⟨s, y, b, rfl, hy, i, rfl⟩
    apply (best_iff_corner hL hd hd' (abs_nonneg s) hy (signed_mem m s ht n) i).mpr
    rcases le_total 0 s with h | h
    · left
      rw [abs_of_nonneg h]
      exact fun _ _ => rfl
    · right
      intro k _
      rw [abs_of_nonpos h]
      unfold high low scaled budget
      ring

end Prony
