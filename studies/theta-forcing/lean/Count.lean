import Sharp
import Regular
import Power

/-! Retain all pairs of a prescribed length and normalize rectangle tests. -/

namespace Theta
noncomputable section

theorem score_shift (ρ z : ℝ) (g k s N : ℕ) (h : s < g → N = 0) :
    (N : ℝ) * ρ ^ (2 * (k + s - g)) * z =
      ρ ^ (2 * k) * (N * ρ ^ (2 * (s - g)) * z) := by
  by_cases hs : s < g
  · simp [h hs]
  rw [Nat.add_sub_assoc (le_of_not_gt hs), Nat.mul_add, pow_add]
  ring

/-- First fix one position, then sum over its partners of complementary length. -/
theorem oneScore_count (ρ : ℝ) (hρ : 0 ≤ ρ) (g : ℕ) (q : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (i : ℕ) (L : List ℕ) :
    (partners g i L : ℝ) * ρ ^ (2 * (i + L.sum - g)) * q g ≤ oneScore ρ q i L := by
  induction L with
  | nil => simp [partners, oneScore]
  | cons j L ih =>
    have hc : partners g i (j :: L) = partners g i L + if i + j = g then 1 else 0 := by
      simp [partners, List.countP_cons]
    rw [oneScore, List.sum_cons, hc, Nat.cast_add, add_mul, add_mul, add_left_comm i j,
      score_shift ρ _ g j _ _ partners_zero, add_comm]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ih (pow_nonneg hρ _))
    by_cases he : i + j = g
    · rw [ite_eq_left he, Nat.cast_one, one_mul, show j + (i + L.sum) - g = L.sum by omega, he]
    · rw [ite_eq_right he, Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (pow_nonneg hρ _) (hq _)

/-- All pairs of total half-length g contribute with their full multiplicity. -/
theorem pairScore_count (ρ : ℝ) (hρ : 0 ≤ ρ) (g : ℕ) (q : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (L : List ℕ) :
    (pairCount g L : ℝ) * ρ ^ (2 * (L.sum - g)) * q g ≤ pairScore ρ q L := by
  induction L with
  | nil => simp [pairCount, pairScore]
  | cons i L ih =>
    rw [pairScore, List.sum_cons, pairCount, Nat.cast_add, add_mul, add_mul,
      score_shift ρ _ g i _ _ pairCount_zero, add_comm]
    exact add_le_add (oneScore_count ρ hρ g q hq i L)
      (mul_le_mul_of_nonneg_left ih (pow_nonneg hρ _))

variable {V : Type} [Fintype V] [Nonempty V]

def stretch (s : V → ℝ) := fun x => 2 * (s x - avg s)

theorem stretch_energy (s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) :
    energy (stretch s) ≤ 1 := by
  have h : energy s ≤ avg s :=
    avg_mono fun x => pow_le_of_le_one (hs x).1 (hs x).2 (by decide)
  have he : energy (stretch s) = 2 ^ 2 * energy (fun x => s x - avg s) := by
    simp only [energy, stretch, mul_pow, avg_mul]
  rw [he, center_energy_eq]
  nlinarith [sq_nonneg (2 * avg s - 1)]

theorem stretch_response (W : Host V) (hr : ∀ x, deg W x = p W) (t : V → ℝ) (x : V) :
    step W (stretch t) x - p W * avg (stretch t) = 2 * (step W t x - p W * avg t) := by
  have h : avg (stretch t) = 0 := by
    unfold stretch
    rw [avg_mul, avg_sub, avg_const, sub_self, mul_zero]
  rw [h, mul_zero, sub_zero, ← hr x, ← step_center]
  simp only [step, stretch, mul_left_comm _ (2 : ℝ), avg_mul]

theorem regular_mean (W : Host V) (hr : ∀ x, deg W x = p W) (t : V → ℝ) :
    (avg fun x => step W t x - p W * avg t) = 0 := by
  have h := adjoint W t (fun _ => 1)
  have h₁ (x : V) : step W (fun _ => 1) x = p W := by
    simp only [step, mul_one]
    exact hr x
  simp only [mul_one, h₁, avg_mul_right] at h
  rw [avg_sub, h, avg_const, mul_comm, sub_self]

/-- Centering both indicators is free on a regular host. Each can then be
doubled while retaining energy at most one. -/
theorem indicator_scale (W : Host V) (hr : ∀ x, deg W x = p W) (s t : V → ℝ)
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) :
    ∃ f : V → ℝ, energy f ≤ 1 ∧ (4 * |cut W s t|) ^ 2 ≤
      energy (fun x => step W f x - p W * avg f) := by
  refine ⟨stretch t, stretch_energy t ht, ?_⟩
  let r := fun x => step W (stretch t) x - p W * avg (stretch t)
  have h : (avg fun x => stretch s x * r x) = 4 * cut W s t := by
    have hx (x : V) : stretch s x * r x =
        4 * (s x * (step W t x - p W * avg t)) -
        (4 * avg s) * (step W t x - p W * avg t) := by
      unfold r
      rw [stretch_response W hr, stretch]
      ring
    simp only [hx, avg_sub, avg_mul, regular_mean W hr, mul_zero, sub_zero, cut]
  have hc := (avg_cs (stretch s) r).trans
    (mul_le_of_le_one_left (energy_nonneg r) (stretch_energy s hs))
  rw [h, mul_pow] at hc
  rw [mul_pow, sq_abs]
  exact hc

theorem corner_range (x : Bool) : 0 ≤ corner x ∧ corner x ≤ 1 := by
  cases x <;> norm_num [corner]

/-- The factor 4 on a rectangle has no slack in the two-point examples. -/
theorem regular_cut_obstruction (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (g : ℕ) (hg : L.Pairwise (fun a b => g ≤ a + b))
    (C : ℝ) (hC : (pairCount g L : ℝ) * ρ ^ (2 * (L.sum - g)) < C) :
    ∃ W : Host Bool, p W = ρ ∧ (∀ x, deg W x = ρ) ∧ 0 < cut W corner corner ∧
      theta W (L.map fun k => 2 * k) - ρ ^ (2 * L.sum) <
        C * (4 * |cut W corner corner|) ^ (2 * g) := by
  obtain ⟨B, hb, he, _, h⟩ := regular_even_probe ρ hρ hρ1 L hL g hg C hC 1 zero_lt_one
  refine ⟨block B, (block_density B).trans hb, fun x => (block_regular B x).trans hb, ?_, ?_⟩
  · rw [block_cut]
    positivity
  · rw [block_cut, abs_of_pos (by positivity), mul_div_cancel₀ _ (by norm_num)]
    exact h

end
end Theta
