import Dual

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {z : Table V} {p : ℝ}

theorem forced_uniform (h : Admissible z p) (hp : 0 < p)
    (u : ∀ r, average z r ≤ value V p) (i : V) :
    ∑ A, z i A = 1 / Fintype.card V := by
  have a := ((adversary_iff (admissible_budget h)).mp u).2
  have e (j : V) : ∑ A, z j A = ∑ A, z i A := by
    by_cases d : j = i
    · rw [d]
    apply mul_left_cancel₀ hp.ne'
    rw [← h.2.2.2 j i (Ne.symm d), ← h.2.2.2 i j d]
    refine sum_congr rfl fun A _ => ?_
    by_cases x : i ∈ A
    · by_cases y : j ∈ A
      · simp [hit, x, y, a A i x j y]
      simp [hit, h.2.1 _ A y, y]
    simp [hit, h.2.1 _ A x, x]
  have t := h.2.2.1
  simp only [marginal_eq h] at t
  rw [Finset.sum_comm, sum_congr rfl (fun j _ => e j), sum_const, card_univ,
    nsmul_eq_mul] at t
  have : Nonempty V := ⟨i⟩
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans t)

theorem strict_loss {n : ℕ} (hn : 0 < n) (h : n ≠ 2 ∧ n ≠ 3) : 1/12 ≤ loss n := by
  by_cases d : n = 1
  · norm_num [loss, d]
  have e : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  unfold loss
  rw [le_sub_iff_add_le, le_div_iff₀ (by linarith : (0 : ℝ) < n)]
  nlinarith

theorem mass_stability (h : Budget z p) {ε : ℝ}
    (u : ∀ r, average z r ≤ value V p + ε) :
    ∑ A, (if A.card = 2 ∨ A.card = 3 then 0 else marginal z A) ≤ 12 * ε := by
  have b : uniform V (average z) ≤ value V p + ε := by
    simpa only [uniform_prob.const] using
      (uniform_prob (V := V)).mono (g := fun _ => value V p + ε) u
  have c := loss_identity h
  calc
    _ ≤ 12 * ∑ A, loss A.card * marginal z A := by
      rw [mul_sum]
      refine sum_le_sum fun A _ => ?_
      by_cases e : A.Nonempty
      · have d := card_pos.mpr e
        have l : 0 ≤ marginal z A := sum_nonneg (h.pos A)
        split
        · exact mul_nonneg (by norm_num) (mul_nonneg (loss_exact d).1 l)
        rename_i x
        linarith [mul_le_mul_of_nonneg_right (strict_loss d (not_or.mp x)) l]
      simp [not_nonempty_iff_eq_empty.mp e, marginal]
    _ ≤ _ := by linarith

end Rescue
