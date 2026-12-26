import Consistency

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

variable {r : ℕ} {b : ℝ} {s : E → ℝ}

def MatchesSigns (c : E → Spin G) (S : Finset E) (t u s : E → ℝ) (z : ℝ) :=
  ∀ i ∈ S, |s i| = 1 ∧ price c (c i) S t u (s i) ≤ z

theorem piece_control (w : Window S t u) {z : ℝ}
    (hs : MatchesSigns c S t u s z) {i : E} (hi : i ∈ S)
    (hd : D ∈ atoms c (c i) S) : shortfall t u (s i) D ≤ z :=
  (single_le_sum (f := shortfall t u (s i))
    (fun _ h => price_piece_nonneg w (hs i hi).1.le (mem_atoms.mp h).1) hd).trans
    (hs i hi).2

theorem signed_square {v : ℝ} (h : |v| = 1) : v * v = 1 := by
  rw [← sq, ← sq_abs, h, one_pow]

theorem positive_on_strong (v : Visible c S) (w : Window S t u)
    (hr : 1 ≤ r) (hb : 0 ≤ b) (hb' : b < 1) (hs : MatchesSigns c S t u s (b ^ r))
    {i : E} (hi : i ∈ S) (ht : b < t i) : 0 < s i * u i := by
  have h := piece_control w hs hi (own_atom v hi)
  rw [shortfall, prod_singleton, prod_singleton] at h
  have hle := pow_le_pow_of_le_one hb hb'.le hr
  rw [pow_one] at hle
  linarith

theorem strong_product (hb : 0 ≤ b) (hb' : b < 1) (hr : 1 ≤ r)
    (hle : D.card ≤ r) (ht : ∀ j ∈ D, b < t j) :
    b ^ r < ∏ j ∈ D, t j := by
  rcases D.eq_empty_or_nonempty with he|hn
  · rw [he, prod_empty]
    exact (pow_le_pow_of_le_one hb hb'.le hr).trans_lt (by rw [pow_one]; exact hb')
  rcases hb.eq_or_lt with he|hp
  · rw [← he, zero_pow (by omega : r ≠ 0)]
    exact prod_pos fun j hj => hb.trans_lt (ht j hj)
  apply (pow_le_pow_of_le_one hb hb'.le hle).trans_lt
  rw [← prod_const]
  exact prod_lt_prod_of_nonempty₀ (fun _ _ => hp) ht hn

theorem align_strong (v : Visible c S) (w : Window S t u)
    (hr : 1 ≤ r) (hw : Width c S r) (hb : 0 ≤ b) (hb' : b < 1)
    (hs : MatchesSigns c S t u s (b ^ r)) :
    Consistent c (S.filter (fun i => b < t i)) s := by
  refine circuits_suffice (filter_subset _ _) (fun i hi =>
    signed_square (hs i (mem_filter.mp hi).1).1) ?_
  intro i hi D hd hD
  have hiS := (mem_filter.mp hi).1
  have hp := strong_product hb hb' hr (hw i hiS D hd)
    (t := t) (fun j hj => (mem_filter.mp (hD hj)).2)
  have hq := piece_control w hs hiS hd
  unfold shortfall at hq
  have h1 : 0 < s i * ∏ j ∈ D, u j := by linarith
  have h2 : 0 < ∏ j ∈ D, s j * u j := by
    refine prod_pos fun j hj => ?_
    obtain ⟨hjs, hjt⟩ := mem_filter.mp (hD hj)
    exact positive_on_strong v w hr hb hb' hs hjs hjt
  rw [prod_mul_distrib] at h2
  have h3 : |∏ j ∈ D, s j| = 1 := by
    rw [abs_prod]
    exact prod_eq_one fun j hj => (hs j (mem_filter.mp (hD hj)).1).1
  have H : |(∏ j ∈ D, s j) * ∏ j ∈ D, u j| = |s i * ∏ j ∈ D, u j| := by
    rw [abs_mul, abs_mul, h3, (hs i hiS).1]
  rw [abs_of_pos h2, abs_of_pos h1] at H
  exact mul_right_cancel₀ (right_ne_zero_of_mul h1.ne') H

variable [Fintype G]

theorem reconstruct (v : Visible c S) (w : Window S t u)
    (hr : 1 ≤ r) (hw : Width c S r) (hb : 0 ≤ b) (hb' : b < 1)
    (hs : MatchesSigns c S t u s (b ^ r)) :
    ∃ y, ∀ i ∈ S, |t i * c i y - u i| ≤ 2 * b ∧
      (b < t i → c i y = s i ∧ |t i * c i y - u i| ≤ b ^ r) := by
  obtain ⟨y, hy⟩ := recover_signs (fun i hi =>
    signed_square (hs i (mem_filter.mp hi).1).1) (align_strong v w hr hw hb hb' hs)
  refine ⟨y, fun i hi => ?_⟩
  by_cases h : b < t i
  · have he := hy i (mem_filter.mpr ⟨hi, h⟩)
    have hp := (hs i hi).1
    have heq : |t i * c i y - u i| = shortfall t u (s i) {i} := by
      rw [he, ← one_mul |t i * s i - u i|, ← hp, ← abs_mul, mul_sub, ← mul_assoc,
        mul_comm (s i) (t i), mul_assoc, signed_square hp, mul_one, shortfall,
        prod_singleton, prod_singleton, abs_of_nonneg]
      exact (le_abs_self (s i * u i) |>.trans (by rw [abs_mul, hp, one_mul]; exact (w i hi).1))
        |> sub_nonneg.mpr
    have hz := heq.le.trans (piece_control w hs hi (own_atom v hi))
    have hle := pow_le_pow_of_le_one hb hb'.le hr
    rw [pow_one] at hle
    exact ⟨hz.trans (by linarith), fun _ => ⟨he, hz⟩⟩
  · refine ⟨(abs_sub _ _).trans ?_, fun ht => (h ht).elim⟩
    rw [abs_mul, spin_abs, mul_one, abs_of_nonneg (t_nonneg w hi)]
    linarith [(w i hi).1]

def loss (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) :=
  corr c a t S - |corr c a u S|

def scale (c : E → Spin G) (S : Finset E) (t u : E → ℝ) :=
  floorFactor t S / (part c t S * part c u S)

theorem scale_pos (c : E → Spin G) (w : Window S t u) :
    0 < scale c S t u :=
  div_pos (floor_pos w) (mul_pos (part_pos c (t_window w)) (part_pos c w))

theorem inverse_bound (v : Visible c S) (w : Window S t u)
    (hr : 1 ≤ r) (hw : Width c S r) (hb : 0 ≤ b) (hb' : b < 1)
    (h : ∀ i ∈ S, loss c (c i) S t u ≤ b ^ r * scale c S t u) :
    ∃ y, ∀ i ∈ S, |t i * c i y - u i| ≤ 2 * b ∧
      (b < t i → |t i * c i y - u i| ≤ b ^ r) := by
  let sign := fun i => if 0 ≤ corr c (c i) u S then (1 : ℝ) else -1
  have hs : MatchesSigns c S t u sign (b ^ r) := by
    intro i hi
    have he : |sign i| = 1 := by unfold sign; split <;> simp
    have hl : gap c (c i) S t u (sign i) = loss c (c i) S t u := by
      unfold gap loss sign
      split
      next hp => rw [one_mul, abs_of_nonneg hp]
      next hp => rw [neg_one_mul, abs_of_neg (lt_of_not_ge hp)]
    refine ⟨he, le_of_mul_le_mul_right ?_ (scale_pos c w)⟩
    refine le_trans ?_ (h i hi)
    rw [← hl, scale, ← mul_div_assoc]
    exact (gap_sandwich c (c i) w he.le).1
  obtain ⟨y, hy⟩ := reconstruct v w hr hw hb hb' hs
  exact ⟨y, fun i hi => ⟨(hy i hi).1, fun ht => ((hy i hi).2 ht).2⟩⟩

theorem gauge_covariance (c : E → Spin G) (a : Spin G)
    (y : G) (h : ∀ i ∈ S, t i * c i y = u i) :
    corr c a u S = a y * corr c a t S := by
  have hw (x : G) : weight c u S x = weight c t S (y + x) := by
    refine prod_congr rfl fun i hi => ?_
    rw [← h i hi, (c i).add, mul_assoc]
  have hp : part c u S = part c t S := by
    unfold part
    rw [show weight c u S = fun x => weight c t S (y + x) from funext hw]
    exact avg_shift y _
  have hm : moment c a u S = a y * moment c a t S := by
    unfold moment
    rw [← avg_shift y (fun x => a x * weight c t S x), ← mul_avg]
    congr 1
    funext x
    rw [hw, a.add, ← mul_assoc, ← mul_assoc, a.self, one_mul]
  rw [corr, corr, hp, hm, mul_div_assoc]

theorem global_rigidity (v : Visible c S) (w : Window S t u) :
    (∀ i ∈ S, corr c (c i) t S = |corr c (c i) u S|) ↔
    ∃ y, ∀ i ∈ S, t i * c i y = u i := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := inverse_bound v w (le_max_left _ _) (width_bound c S)
      (b := 0) le_rfl zero_lt_one (by
        intro i hi
        rw [loss, h i hi, sub_self]
        exact mul_nonneg (by positivity) (scale_pos c w).le)
    exact ⟨y, fun i hi => sub_eq_zero.mp (abs_nonpos_iff.mp
      (by simpa using (hy i hi).1))⟩
  · rintro ⟨y, hy⟩ i _
    rw [gauge_covariance c (c i) y hy, abs_mul, spin_abs, one_mul]
    exact (abs_of_nonneg ((abs_nonneg _).trans (domination c (c i) w))).symm

end Frustration
