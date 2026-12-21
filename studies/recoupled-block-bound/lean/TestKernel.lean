import SupportRank
import Means

/-! # A projection estimate with a symmetric test kernel -/

namespace BlockBound
open Finset

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]

/-- Normalize the projector to reproduce the trace against the uniform mean.
The same kernel works for all test matrices of the given form. -/
theorem test_projector (B : Ω → I → ℝ) :
    ∃ P : Ω → Ω → ℝ,
      mean (fun z : Ω × Ω => (P z.1 z.2)^2) ≤ (Fintype.card I : ℝ) + 1 ∧
      ∀ (V : Ω → I → ℝ) (d : Ω → ℝ) (Q : Ω → Ω → ℝ),
        (∀ x y, Q x y = d x + d y + ∑ i, (V x i * B y i + V y i * B x i)) →
        mean (fun z : Ω × Ω => P z.1 z.2 * Q z.1 z.2) = mean (fun x => Q x x) := by
  let f : Option I → Ω → ℝ
    | none => fun _ => 1
    | some i => fun x => B x i
  obtain ⟨P, symm, fixf, hp⟩ := projector f
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hp
  have hM : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun x y => (Fintype.card Ω : ℝ) * P x y, ?_, ?_⟩
  · simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_pow,
      mul_pow, ← mul_sum, ← sq]
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero 2 hM)]
  intro V d Q form
  have hrow (x : Ω) : (∑ y, P x y) = 1 := by
    simpa only [f, mul_one] using fixf none x
  have hd (x : Ω) : (∑ y, P x y * d x) = d x := by
    rw [← sum_mul, hrow, one_mul]
  have hd' : (∑ x, ∑ y, P x y * d y) = ∑ x, d x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simpa only [symm x] using hd x
  have hv := contract P V B (fun x i => fixf (some i) x)
  have hv' : (∑ x, ∑ y, P x y * ∑ i, V y i * B x i) =
      ∑ x, ∑ i, V x i * B x i := by
    rw [sum_comm]
    refine Eq.trans ?_ hv
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [symm y x]
  have htrace : (∑ x, ∑ y, P x y * Q x y) = ∑ x, Q x x := by
    simp only [form, sum_add_distrib, mul_add, hd, hd', hv, hv']
  simp only [mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, mul_assoc,
    ← mul_sum, htrace]
  rw [mul_div_mul_left _ _ hM]

omit [Nonempty Ω] in
/-- Cauchy--Schwarz in the uniform mean. -/
theorem test_cauchy (f g : Ω → ℝ) :
    mean (fun x => f x * g x) ^ 2 ≤ mean (fun x => (f x)^2) * mean (fun x => (g x)^2) := by
  simp only [mean, div_mul_div_comm, pow_two]
  exact div_le_div_of_nonneg_right
    (by simpa only [pow_two] using sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

omit [Nonempty Ω] in
/-- Squared distance from a reproducing kernel to the test matrix. -/
theorem test_distance (P Q : Ω → Ω → ℝ)
    (hp : mean (fun z : Ω × Ω => (P z.1 z.2)^2) ≤ (Fintype.card I : ℝ) + 1)
    (hq : mean (fun z : Ω × Ω => P z.1 z.2 * Q z.1 z.2) = mean (fun x => Q x x)) :
    mean (fun z : Ω × Ω => (P z.1 z.2 - Q z.1 z.2)^2) ≤
      (Fintype.card I : ℝ) + 1 - 2 * mean (fun x => Q x x) +
      mean (fun z : Ω × Ω => (Q z.1 z.2)^2) := by
  simp only [sub_sq, mul_assoc, mean_plus, mean_minus, mean_scale, hq]
  exact add_le_add_left (sub_le_sub_right hp _) _

/-- The effective dimension is always nonnegative. -/
theorem tested_dim (B V : Ω → I → ℝ) (d : Ω → ℝ) (Q : Ω → Ω → ℝ)
    (form : ∀ x y, Q x y = d x + d y + ∑ i, (V x i * B y i + V y i * B x i)) :
    0 ≤ (Fintype.card I : ℝ) + 1 - 2 * mean (fun x => Q x x) +
      mean (fun z : Ω × Ω => (Q z.1 z.2)^2) := by
  obtain ⟨P, hp, htrace⟩ := test_projector B
  exact (mean_nonnegative fun _ => sq_nonneg _).trans
    (test_distance P Q hp (htrace V d Q form))

/-- Subtracting a test matrix from the projector reduces both the trace
and the dimension term in the Cauchy--Schwarz estimate. -/
theorem tested_rank (L : ℝ) (W B : Ω → I → ℝ) (R : Ω → Ω → ℝ)
    (eq : ∀ x y, R x y = L - (∑ i, W x i * B y i) - (∑ i, W y i * B x i))
    (diag : ∀ x, R x x = L)
    (V : Ω → I → ℝ) (d : Ω → ℝ) (Q : Ω → Ω → ℝ)
    (form : ∀ x y, Q x y = d x + d y + ∑ i, (V x i * B y i + V y i * B x i)) :
    (L - mean (fun z : Ω × Ω => Q z.1 z.2 * R z.1 z.2))^2 ≤
      ((Fintype.card I : ℝ) + 1 - 2 * mean (fun x => Q x x) +
        mean (fun z : Ω × Ω => (Q z.1 z.2)^2)) *
      mean (fun z : Ω × Ω => (R z.1 z.2)^2) := by
  obtain ⟨P, hp, htrace⟩ := test_projector B
  have hr : mean (fun z : Ω × Ω => P z.1 z.2 * R z.1 z.2) = L := by
    refine (htrace (fun x i => -W x i) (fun _ => L / 2) R ?_).trans ?_
    · intro x y
      simp only [eq, neg_mul, sum_add_distrib, sum_neg_distrib]
      ring
    · simp only [diag, mean_const]
  have hcs := test_cauchy (fun z : Ω × Ω => P z.1 z.2 - Q z.1 z.2)
    (fun z => R z.1 z.2)
  simp only [sub_mul, mean_minus, hr] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right
    (test_distance P Q hp (htrace V d Q form)) (mean_nonnegative fun _ => sq_nonneg _))

/-- The zero test gives the uncorrected rank inequality. -/
theorem plain_rank (L : ℝ) (W B : Ω → I → ℝ) (R : Ω → Ω → ℝ)
    (eq : ∀ x y, R x y = L - (∑ i, W x i * B y i) - (∑ i, W y i * B x i))
    (diag : ∀ x, R x x = L) :
    L^2 ≤ ((Fintype.card I : ℝ) + 1) * mean (fun p : Ω × Ω => R p.1 p.2 ^ 2) := by
  simpa only [zero_mul, mean_const, sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] using tested_rank L W B R eq diag (fun _ _ => 0) (fun _ => 0)
      (fun _ _ => 0) (by intros; simp)

end BlockBound
