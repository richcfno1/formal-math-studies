import Tradeoff
import Optimal

/-! Exact forcing at the random value and two explicit thresholds. -/

namespace Theta

variable {V : Type} [Fintype V] [Nonempty V]

theorem zero_density (W : Host V) (h : p W = 0) (x y : V) : W.w x y = 0 := by
  by_contra hn
  have hd : 0 < deg W x := avg_pos_at (W.lo x) (x := y) (lt_of_le_of_ne (W.lo x y) (Ne.symm hn))
  exact h.le.not_gt (avg_pos_at (deg_lo W) (x := x) hd)

omit [Nonempty V] in
theorem cut_singleton (W : Host V) [DecidableEq V] (x y : V) :
    cut W (fun i => if x = i then 1 else 0) (fun j => if y = j then 1 else 0) =
      ((W.w x y - p W) / Fintype.card V) / Fintype.card V := by
  simp only [cut, step, avg, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq,
    mul_ite, mul_one, mul_zero, mul_one_div, sub_div]

theorem forced_constant (W : Host V) (n : ℕ)
    (h : ∀ u v, Test u → Test v → |cut W u v| ^ n ≤ 0) (x y : V) :
    W.w x y = p W := by
  classical
  let f (i j : V) : ℝ := if i = j then 1 else 0
  have ht (i : V) : Test (f i) := by
    intro j
    unfold f
    split <;> norm_num
  have hz := h _ _ (ht x) (ht y)
  unfold f at hz
  rw [cut_singleton] at hz
  by_contra hn
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact hz.not_gt (pow_pos (abs_pos.mpr
    (div_ne_zero (div_ne_zero (sub_ne_zero.mpr hn) hc) hc)) _)

theorem constant_path (W : Host V) (hw : ∀ x y, W.w x y = p W) (k : ℕ) (x y : V) :
    path W k x y = p W ^ (k+1) := by
  induction k generalizing x with
  | zero => simpa only [pow_one, zero_add, path, walk] using hw x y
  | succ k ih =>
    change (avg fun z => W.w x z * path W k z y) = _
    simp only [hw, ih, avg_const, pow_succ' (p W) (k+1)]

theorem constant_theta (W : Host V) (hw : ∀ x y, W.w x y = p W)
    (L : List ℕ) (hL : ∀ j ∈ L, 0 < j) :
    theta W (L.map fun j => 2*j) = p W ^ (2*L.sum) := by
  have h (x y : V) :
      ((L.map (fun j => 2*j)).map fun j => path W (j-1) x y).prod = p W ^ (2*L.sum) := by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨hj, hl⟩ := List.forall_mem_cons.mp hL
      rw [List.map_cons, List.map_cons, List.prod_cons, constant_path W hw,
        Nat.sub_add_cancel (by omega : 1 ≤ 2*j), ih hl, List.sum_cons, Nat.mul_add, pow_add]
  simp only [theta, h, avg_const]

/-- Equality with the random benchmark singles out the constant kernel. -/
theorem theta_equality (W : Host V) (a b : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k) :
    evenTheta W a b L = p W ^ (2 * (a+b+L.sum)) ↔ ∀ x y, W.w x y = p W := by
  constructor
  · intro he
    rcases (p_lo W).eq_or_lt with h | h
    · exact fun x y => (zero_density W h.symm x y).trans h
    apply forced_constant W (2*(a+b))
    intro u v hu hv
    simpa only [he, sub_self, mul_zero] using theta_linear W a b L ha hb hL h u v hu hv
  · intro hw
    simpa only [evenTheta, List.sum_cons, Nat.add_assoc] using
      constant_theta W hw (a :: b :: L)
        (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, hL⟩⟩)

theorem spine_equality (W : Host V) (s : Spine) (m : ℕ) :
    moment W s (m+2) = (p W ^ size s) ^ (m+2) ↔ ∀ x y, W.w x y = p W := by
  constructor
  · intro he
    rcases (p_lo W).eq_or_lt with h | h
    · exact fun x y => (zero_density W h.symm x y).trans h
    apply forced_constant W (2*len s)
    intro u v hu hv
    have hl := cut_log W s m h u v hu hv
    have hd := (pow_pos (pow_pos h (size s)) (m+2)).ne'
    rw [logGap, he, div_self hd, Real.log_one, mul_zero, div_pow] at hl
    have hz := nonpos_of_mul_nonpos_right hl (by positivity)
    rw [Even.pow_abs ⟨len s, two_mul _⟩]
    simpa only [zero_mul] using (div_le_iff₀ (pow_pos h _)).mp hz
  · intro hw
    have hr (x : V) : deg W x = p W := by simp only [deg, funext (hw x), avg_const]
    have hk (x y : V) : kernel W s x y = p W ^ size s := by
      rw [regular_kernel W hr, constant_path W hw, Nat.sub_add_cancel (len_pos s), size,
        pow_add, mul_comm]
    simp only [moment, hk, avg_const]

/-- The three branches have lengths 2, 4 and 4. -/
theorem example_threshold (q : ℝ) : Admissible 1 2 [2] (1/2) q ↔ 6 ≤ q := by
  simpa using theta_threshold 1 2 [2] (1/2) q (by norm_num) (by norm_num)
    (by decide) (by decide) (by simp) (by decide)

theorem example_coefficient (C : ℝ) :
    CutCoefficient [1,2,2] 3 (1/2) C ↔ C ≤ 1/8 := by
  have hc : pairCount 3 [1,2,2] = 2 := by decide
  rw [best_cut _ _ _ _ (by norm_num) (by norm_num) (by simp) (by decide), hc]
  norm_num

end Theta
