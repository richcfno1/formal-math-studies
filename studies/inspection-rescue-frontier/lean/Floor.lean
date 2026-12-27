import Moments

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

theorem count_bound (i : V) (T : Finset V) (r : Equiv.Perm V) : count i T r ≤ flags i T := by
  rw [count_formula, flags]
  refine sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · simp [e, earlier, off]
  unfold earlier off hit
  split_ifs <;> norm_num

omit [Fintype V] in
theorem count_gap (i : V) (T : Finset V) (r : Equiv.Perm V) :
    count i T r = 0 ∨ 1 ≤ count i T r := by
  by_cases h : ∀ j ∈ T, ¬ r j < r i
  · exact Or.inl (sum_eq_zero fun j hj => by simp [earlier, h j hj])
  push Not at h
  obtain ⟨j,hj,lt⟩ := h
  right
  calc
    1 = earlier i j r := by simp [earlier, lt]
    _ ≤ count i T r := single_le_sum (f := fun k => earlier i k r)
      (fun k _ => by unfold earlier; split <;> norm_num) hj

omit [Fintype V] in
theorem rebate_nonneg (i : V) (T : Finset V) (r : Equiv.Perm V) : 0 ≤ rebate i T r := by
  unfold rebate win
  rcases count_gap i T r with h|h
  · simp [h]
  split <;> linarith

theorem packing (i : V) (T : Finset V) (r : Equiv.Perm V) :
    count i T r * (count i T r - 1) ≤ flags i T * rebate i T r := by
  rcases count_gap i T r with h|h
  · simp [rebate, win, h]
  have ne : count i T r ≠ 0 := by linarith
  simp only [rebate, win, ne, ↓reduceIte]
  nlinarith [mul_le_mul_of_nonneg_right (count_bound i T r) (sub_nonneg.mpr h)]

theorem expected_pairs (s : Search V) (i : V) (T : Finset V) :
    s (fun r => count i T r * (count i T r - 1)) =
    ∑ j, ∑ k, hit j T * hit k T * s (last i j k) := by
  simp_rw [← count_pair]
  rw [expect_sum s univ (fun j r => ∑ k, hit j T * hit k T * last i j k r)]
  refine sum_congr rfl fun j _ => ?_
  rw [expect_sum s univ (fun k r => hit j T * hit k T * last i j k r)]
  exact sum_congr rfl fun k _ => expect_mul _ _ _

theorem rebate_floor {s : Search V} (hs : Prob s) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ i j k, Valid i j k → c ≤ s (last i j k)) (i : V) (T : Finset V) :
    c * (flags i T - 1) ≤ s (rebate i T) := by
  by_cases hz : flags i T ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)).trans
      (hs.pos _ (rebate_nonneg i T))
  apply le_of_mul_le_mul_left _ (lt_of_not_ge hz)
  calc
    _ = c * (flags i T * (flags i T - 1)) := by ring
    _ ≤ s (fun r => count i T r * (count i T r - 1)) := by
      rw [← flags_pair, expected_pairs, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      by_cases e : Valid i j k
      · rw [tri_eq i j k e, mul_one, mul_comm c]
        exact mul_le_mul_of_nonneg_left (bound i j k e) (by unfold hit; split_ifs <;> norm_num)
      simp [(zero_case s i j k e).1, (zero_case s i j k e).2]
    _ ≤ _ := by rw [← expect_mul]; exact hs.mono (packing i T)

theorem robust_floor {s : Search V} (hs : Prob s) {p c a : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hr : ∀ i, rank s i ≤ m V / 2 + a)
    (ht : ∀ i j k, Valid i j k → c ≤ s (last i j k)) :
    Guarantees s p (value V p - p * a - u V p * (1/3 - c)) := by
  refine ⟨hs, fun i q hq => ?_⟩
  rw [payoff_formula hs hq]
  have e : q (fun T => c * (flags i T - 1)) = c * u V p := by
    rw [expect_mul q c (fun T => flags i T - 1)]
    change c * q (flags i - (fun _ => 1)) = _
    rw [map_sub, flags_expectation hq, hq.1.mass, u]
  have l := hq.1.mono (rebate_floor hs hc ht i)
  rw [e] at l
  unfold value u at *
  nlinarith [mul_le_mul_of_nonneg_left (hr i) hp]

theorem sufficient {s : Search V} {p : ℝ} (hs : Prob s) (hp : 0 ≤ p) (hb : Balanced s) :
    Guarantees s p (value V p) := by
  have t := robust_floor (a := 0) (c := 1/3) hs hp (by norm_num)
    (fun i => by rw [hb.1 i]; simp) (fun i j k v => (hb.2 i j k v).ge)
  simpa using t

end Rescue
