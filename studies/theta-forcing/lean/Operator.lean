import Surplus
import Count
import ThetaFold

/-! From path fluctuations to operator tests and rectangle discrepancies. -/

namespace Theta

variable {V : Type} [Fintype V] [Nonempty V]

/-- A centered test ignores the constant part of the path kernel. -/
theorem path_test_energy (W : Host V) (n : ℕ) (hn : 1 ≤ n) (f : V → ℝ) (hf : energy f ≤ 1) :
    energy (walk W n (fun x => f x - avg f)) ≤ pathGap W n := by
  let g := fun x => f x - avg f
  have hg : avg g = 0 := by simp only [g, avg_sub, avg_const, sub_self]
  rw [pathGap, hs_rows]
  apply avg_mono
  intro x
  have he : (avg fun y => (path W (n - 1) x y - p W ^ n) * g y) = walk W n g x := by
    simp only [sub_mul, avg_sub, path_test, avg_mul, hg, mul_zero, sub_zero,
      Nat.sub_add_cancel hn]
  change walk W n g x ^ 2 ≤ _
  rw [← he]
  exact (avg_cs _ g).trans
    (mul_le_of_le_one_right (energy_nonneg _) ((center_energy f).trans hf))

/-- All unordered pairs contribute powers of the same centered operator test. -/
theorem regular_operator (W : Host V) (L : List ℕ) (hr : ∀ x, deg W x = p W)
    (hL : ∀ k ∈ L, 0 < k) (f : V → ℝ) (hf : energy f ≤ 1) :
    p W ^ (2 * L.sum) +
      pairScore (p W) (fun n => energy (fun x => step W f x - p W * avg f) ^ n) L ≤
      theta W (L.map fun k => 2 * k) := by
  rw [← paired_eq_theta]
  refine le_trans ?_ (regular_pairs W L hr hL)
  refine add_le_add le_rfl (pairScore_mono (p_lo W) ?_ L hL)
  intro n hn
  have hn' : 1 ≤ n := by omega
  exact (regular_gain W n f hf hn' hr).trans (path_test_energy W n hn' f hf)

theorem regular_cut (W : Host V) (L : List ℕ) (hr : ∀ x, deg W x = p W)
    (hL : ∀ k ∈ L, 0 < k) (s t : V → ℝ)
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) :
    p W ^ (2 * L.sum) + pairScore (p W) (fun n => (4 * |cut W s t|) ^ (2 * n)) L ≤
      theta W (L.map fun k => 2 * k) := by
  obtain ⟨f, hf, he⟩ := indicator_scale W hr s t hs ht
  refine le_trans ?_ (regular_operator W L hr hL f hf)
  refine add_le_add le_rfl (pairScore_mono (p_lo W) ?_ L hL)
  intro n _
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) he n

/-- Compare the centered bare path with the decorated kernel at its predicted mean. -/
theorem spine_path_gap (W : Host V) (s : Spine) :
    (p W ^ extra s) ^ 2 * pathGap W (len s) ≤
      2 * (fluct W s + (extra s : ℝ) ^ 2 * variance W) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (kernel_error W s)) (by norm_num))
  unfold pathGap fluct hs energy
  simp only [← avg_mul, ← avg_add]
  apply avg_mono
  intro z
  simp only [size, pow_add]
  nlinarith only [sq_nonneg (2 * kernel W s z.1 z.2 -
    p W ^ len s * p W ^ extra s - p W ^ extra s * path W (len s - 1) z.1 z.2)]

/-- The degree and kernel contributions use the same surplus. -/
theorem combine_gap {q t K F D G : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : t ≤ 1)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D) (h : t * G ≤ 2 * (F + K * D)) :
    q * t * (G + D) ≤ (4 * K + 2) * (F + q * D / 2) := by
  linarith only [mul_le_mul_of_nonneg_left h hq, mul_le_of_le_one_left hF hq',
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hD ht) hq, mul_nonneg hK hF]

/-- A fixed-density operator estimate for any decorated path and moment at least two. -/
theorem spine_operator (W : Host V) (s : Spine) (m : ℕ) (he : 2 ≤ size s) (hp : 0 < p W)
    (f : V → ℝ) (hf : energy f ≤ 1) :
    (p W ^ size s) ^ m * p W ^ (2 * size s - 1) * (p W ^ extra s) ^ 2 *
      energy (fun x => step W f x - p W * avg f) ^ len s ≤
      4 ^ len s * (4 * (extra s : ℝ) ^ 2 + 2) * surplus W s m := by
  have hg := (center_gain W (len s) f hf (len_pos s)).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (path_test_energy W (len s) (len_pos s) f hf) le_rfl) (by positivity))
  have hc := combine_gap (pow_nonneg hp.le (2 * size s - 1)) (pow_le_one₀ hp.le (p_hi W))
    (pow_le_one₀ (pow_nonneg hp.le _) (pow_le_one₀ hp.le (p_hi W))) (sq_nonneg _)
    (fluct_nonneg W s) (show 0 ≤ variance W from energy_nonneg _) (spine_path_gap W s)
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (surplus_split W s m he hp) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 4 ^ len s * (p W ^ size s) ^ m by positivity)]

end Theta
