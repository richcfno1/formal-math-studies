import Sharp
import Regular
import Surplus

/-! On regular hosts the decorations of a path contribute only a scalar.
Repeated path lengths then give sharpness for every decorated spine moment. -/

namespace Theta

variable {V : Type} [Fintype V]

theorem regular_kernel (W : Host V) (hr : ∀ x, deg W x = p W) (s : Spine) (x y : V) :
    kernel W s x y = p W ^ extra s * path W (len s - 1) x y := by
  induction s generalizing x with
  | link t u =>
    simp only [kernel, regular_root W hr, extra, pow_add, len, Nat.sub_self, path, walk]
    ring
  | extend t s ih =>
    have hp : path W (len s) x y =
        avg fun z => W.w x z * path W (len s - 1) z y := by
      conv_lhs => rw [← Nat.sub_add_cancel (len_pos s)]
      rfl
    simp only [kernel, ih, regular_root W hr, extra, pow_add, len, Nat.add_sub_cancel,
      hp, mul_left_comm (W.w x _) (p W ^ extra s), avg_mul, mul_assoc]

theorem regular_moment (W : Host V) (hr : ∀ x, deg W x = p W) (s : Spine) (r : ℕ) :
    moment W s r =
      (p W ^ extra s) ^ r * theta W (List.replicate r (len s)) := by
  simp only [moment, regular_kernel W hr, mul_pow, avg_mul, theta, List.map_replicate,
    List.prod_replicate]

theorem regular_surplus (W : Host V) (hr : ∀ x, deg W x = p W) (s : Spine) (m : ℕ) :
    surplus W s m = (p W ^ extra s) ^ (m + 2) *
      (theta W (List.replicate (m + 2) (len s)) -
        p W ^ (List.replicate (m + 2) (len s)).sum) := by
  rw [surplus, regular_moment W hr, size, pow_add (p W) (len s), mul_pow,
    List.sum_replicate,
    smul_eq_mul, Nat.mul_comm (m+2), pow_mul, mul_sub, mul_comm ((p W ^ len s) ^ (m + 2))]

theorem block_spine_upper (B : Probe) (s : Spine) (m : ℕ) :
    surplus (block B) s m ≤
      (B.ρ ^ extra s) ^ (m + 2) * ((m + 2).choose 2 : ℝ) * B.ε ^ (2 * len s) := by
  have hr (x : Bool) : deg (block B) x = p (block B) :=
    (block_regular B x).trans (block_density B).symm
  have hl : ∀ k ∈ List.replicate (m + 2) (len s), 0 < k := by
    intro k hk
    rw [(List.mem_replicate.mp hk).2]
    exact len_pos s
  have h := block_upper B _ hl (2 * len s) (List.pairwise_replicate.mpr
    (Or.inr (two_mul (len s)).le))
  rw [List.length_replicate] at h
  rw [regular_surplus (block B) hr, ← block_density B, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (pow_nonneg (p_lo _) _) _)

theorem spine_sharp_local (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (s : Spine) (m : ℕ)
    (q C : ℝ) (hq : q < (2 * len s : ℕ)) (hC : 0 ≤ C) (r : ℝ) (hr : 0 < r) :
    ∃ B : Probe, B.ρ = ρ ∧ 0 < B.ε ∧ B.ε < r ∧
      C * surplus (block B) s m < |cut (block B) corner corner| ^ q := by
  obtain ⟨B, hb, he, hs, h⟩ := small_probe ρ hρ hρ1 (2 * len s) q
    (C * ((ρ ^ extra s) ^ (m + 2) * ((m + 2).choose 2 : ℝ))) r hq (by positivity) hr
  refine ⟨B, hb, he, hs, ?_⟩
  rw [block_cut, abs_of_pos (by positivity)]
  rw [← hb, mul_assoc C] at h
  exact (mul_le_mul_of_nonneg_left (block_spine_upper B s m) hC).trans_lt h

theorem spine_sharp (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (s : Spine) (m : ℕ)
    (q C : ℝ) (hq : q < (2 * len s : ℕ)) (hC : 0 ≤ C) :
    ∃ W : Host Bool, p W = ρ ∧ 0 < cut W corner corner ∧
      C * surplus W s m < |cut W corner corner| ^ q := by
  obtain ⟨B, hb, he, _, h⟩ := spine_sharp_local ρ hρ hρ1 s m q C hq hC 1 zero_lt_one
  refine ⟨block B, (block_density B).trans hb, ?_, h⟩
  rw [block_cut]
  positivity

end Theta
