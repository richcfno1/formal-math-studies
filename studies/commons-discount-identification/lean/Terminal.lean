import Paths

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

def debt (v : J → ℝ) := ∑ j, max (-v j) 0

variable {g u b x z : J → ℝ} {y : ℕ → J → ℝ}

theorem debt_step (hA : Interior A) {s : ℝ} (hs : ∀ j, ∑ k, entry A j k ≤ s)
    (v : J → ℝ) (hx : Positive x) (hz : Positive z) :
    debt (forward A (v + relative x z)) ≤ s * (debt v + Fintype.card J) := by
  let e (j : J) := max (-v j) 0 + 1
  have he (j : J) : 0 ≤ e j := add_nonneg (le_max_right _ _) zero_le_one
  calc
    debt (forward A (v + relative x z)) ≤ ∑ k, ∑ j, entry A j k * e j := by
      refine sum_le_sum fun k _ => max_le ?_ ?_
      · unfold forward
        rw [← sum_neg_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ (hA.1 j k).le
        change -(v j + (z j / x j - 1)) ≤ max (-v j) 0 + 1
        linarith [le_max_left (-v j) 0, div_pos (hz j) (hx j)]
      · exact sum_nonneg fun j _ => mul_nonneg (hA.1 j k).le (he j)
    _ ≤ ∑ j, s * e j := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hs j) (he j)
    _ = _ := by simp [← mul_sum, e, sum_add_distrib, debt]

variable [Nonempty J]

/-- The lower bound is uniform even if the realized log path diverges. -/
theorem tangent_debt (hA : Interior A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b x : J → ℝ) (y : ℕ → J → ℝ), Inside b x →
      Legal b y → ∀ n, debt (tangent A b x y n) ≤ K := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ∑ k, entry A j k) univ_nonempty
  let s := ∑ k, entry A j k
  have hs : 0 ≤ s := sum_nonneg fun k _ => (hA.1 j k).le
  have hs' : 0 < 1-s := sub_pos.mpr (hA.2 j)
  let K := (Fintype.card J : ℝ) / (1-s)
  have hk : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) hs'.le
  refine ⟨K, hk, ?_⟩
  intro b x y hx hy n
  induction n with
  | zero => simpa [debt, tangent] using hk
  | succ n ih =>
    rw [tangent]
    refine (debt_step hA (fun k => hj k (mem_univ k)) _ hx.2 (hy n).2).trans ?_
    have he : K * (1-s) = Fintype.card J := div_mul_cancel₀ _ hs'.ne'
    change s * _ ≤ K
    nlinarith [mul_le_mul_of_nonneg_left ih hs,
      mul_nonneg hs'.le (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

theorem terminal_small (hA : Interior A) (hq : Positive q) (hd : Patient d)
    (hx : Inside b x) (hy : Legal b y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, -(d^n * pair q (tangent A b x y n)) ≤ ε := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ q univ_nonempty
  obtain ⟨K,_,hk⟩ := tangent_debt hA
  have conv : Tendsto (fun n : ℕ => d^n * (q j * K)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd.1.le hd.2).mul_const (q j * K)
  filter_upwards [conv.eventually (gt_mem_nhds hε)] with n hn
  rw [← mul_neg]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd.1.le n)) (le_of_lt hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk b x y hx hy n) (hq j).le)
  unfold pair debt
  rw [← sum_neg_distrib, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hq k).le).trans
    (mul_le_mul_of_nonneg_right (hj k (mem_univ k)) (le_max_right _ _))

end Commons
