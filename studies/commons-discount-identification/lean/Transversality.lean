import Terminal

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

variable {g u b x z : J → ℝ} {y : ℕ → J → ℝ}

theorem pair_diff (q v w : J → ℝ) : pair q v - pair q w = pair q (v-w) := by
  simp [pair, mul_sub, sum_sub_distrib]

omit [Fintype J] in
theorem cancel_residual (hx : Inside b x) (he : Euler b c q x)
    (z : J → ℝ) (j : J) :
    c j * relative x z j + (q j - c j) * relative (b-x) (b-z) j = 0 := by
  have hxj := (hx.1 j).ne'
  have hrj : b j - x j ≠ 0 := (hx.2 j).ne'
  simp only [relative, Pi.sub_apply]
  field_simp
  linear_combination -(z j - x j) * he j

theorem bellman_identity (hq : Resolves A c d q) (hx : Inside b x)
    (he : Euler b c q x) (v z : J → ℝ) :
    pair c (v + relative x z) + d * pair q (forward A (v + relative (b-x) (b-z))) =
      pair q v := by
  rw [transpose_pair]
  unfold pair
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : d * A q j = q j - c j := by
    have h : q j = c j + d * A q j := congrFun hq j
    linarith
  rw [← mul_assoc, e, Pi.add_apply, Pi.add_apply]
  linarith [cancel_residual hx he z j]

def slack (A : Tech J) (g u b c q x : J → ℝ) (d : ℝ) (y : ℕ → J → ℝ) (t : ℕ) :=
  pair q (tangent A b x y t) - d * pair q (tangent A b x y (t+1)) -
    (reward A g u b c y t - reward A g u b c (repeatShare x) t)

theorem slack_cert (hA : Interior A) (hc : Positive c)
    (hq : Resolves A c d q) (hx : Inside b x) (hy : Legal b y)
    (he : Euler b c q x) (g u : J → ℝ) (t : ℕ) :
    0 ≤ slack A g u b c q x d y t ∧
    (∀ j, y t j ≠ x j → 0 < slack A g u b c q x d y t) := by
  unfold slack
  rw [tangent, ← bellman_identity hq hx he _ (y t), add_sub_cancel_right]
  unfold reward
  rw [pair_diff, add_sub_add_comm]
  have h := path_upper hA hx hy g u t
  have hle := add_le_add h (log_upper hx.1 (hy t).1)
  refine ⟨sub_nonneg.mpr (pair_mono hc hle), ?_⟩
  intro j hj
  exact sub_pos.mpr (pair_strict hc hle (j := j)
    (add_lt_add_of_le_of_lt (h j) (log_strict hx.1 (hy t).1 hj)))

theorem regret_formula (A : Tech J) (g u b c q x : J → ℝ) (d : ℝ) (y : ℕ → J → ℝ) (n : ℕ) :
    prefixValue A g u b c d (repeatShare x) n - prefixValue A g u b c d y n =
    d^n * pair q (tangent A b x y n) +
    ∑ t ∈ range n, d^t * slack A g u b c q x d y t := by
  unfold prefixValue
  induction n with
  | zero => simp [tangent, pair]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, add_sub_add_comm, ih, pow_succ]
    unfold slack
    ring

end Commons
