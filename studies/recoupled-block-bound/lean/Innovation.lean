import PairTest

/-! # Symmetric tests from normalized prediction errors -/

namespace BlockBound
open Finset
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- The sign is positive on a hit and negative on a miss. -/
def signBit (S : Ω → Finset I) (x : Ω) (i : I) : ℝ :=
  1 - 2 * absent S x i

/-- The coefficient array already includes the coordinate normalization. -/
def innov (S : Ω → Finset I) (a : Ω → I → ℝ) (x y : Ω) : ℝ :=
  ∑ i, (a x i * signBit S y i + a y i * signBit S x i)

omit [Fintype Ω] [Fintype I] in
theorem signBit_sq (S : Ω → Finset I) (x : Ω) (i : I) :
    (signBit S x i)^2 = 1 := by
  unfold signBit absent
  split <;> norm_num

omit [Fintype Ω] in
theorem innov_form (S : Ω → Finset I) (a : Ω → I → ℝ) :
    ∃ (V : Ω → I → ℝ) (d : Ω → ℝ), ∀ x y,
      innov S a x y = d x + d y +
        ∑ i, (V x i * absent S y i + V y i * absent S x i) := by
  refine ⟨fun x i => -2 * a x i, fun x => ∑ i, a x i, ?_⟩
  intro x y
  unfold innov signBit
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem innov_factor (f g : Ω → ℝ) :
    mean (fun z : Ω × Ω => f z.1 * g z.2) = mean f * mean g := by
  rw [mean_pair (fun x y => f x * g y)]
  simp only [mean_scale]
  rw [mul_comm (mean f), ← mean_scale (mean g)]
  exact mean_equiv _ _ fun x => mul_comm _ _

/-- The two direct and the two crossed terms each give the same
contribution after swapping the sampled rows. -/
theorem innov_pair (f g u v : Ω → ℝ) :
    mean (fun z : Ω × Ω =>
      (f z.1 * g z.2 + f z.2 * g z.1) * (u z.1 * v z.2 + u z.2 * v z.1)) =
      2 * (mean (fun x => f x * u x) * mean (fun x => g x * v x)) +
      2 * (mean (fun x => f x * v x) * mean (fun x => u x * g x)) := by
  calc
    _ = mean (fun z : Ω × Ω =>
        (f z.1 * u z.1) * (g z.2 * v z.2) + (g z.1 * v z.1) * (f z.2 * u z.2) +
        ((f z.1 * v z.1) * (u z.2 * g z.2) + (u z.1 * g z.1) * (f z.2 * v z.2))) := by
      apply mean_equiv
      intro z
      ring
    _ = _ := by
      simp only [mean_plus]
      rw [innov_factor (fun x => f x * u x) (fun x => g x * v x),
        innov_factor (fun x => g x * v x) (fun x => f x * u x),
        innov_factor (fun x => f x * v x) (fun x => u x * g x),
        innov_factor (fun x => u x * g x) (fun x => f x * v x)]
      ring

theorem innov_trace (S : Ω → Finset I) (a : Ω → I → ℝ) (e : I → ℝ)
    (diag : ∀ i, mean (fun x => a x i * signBit S x i) = e i) :
    mean (fun x => innov S a x x) = 2 * ∑ i, e i := by
  unfold innov
  rw [mean_sum (fun x i => a x i * signBit S x i + a x i * signBit S x i), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mean_plus, diag, two_mul]

variable [Nonempty Ω]

/-- Off-diagonal products vanish by orthogonality and the triangular
condition. Each diagonal contribution has second moment twice its charge. -/
theorem innov_square (S : Ω → Finset I) (a : Ω → I → ℝ) (e : I → ℝ)
    (diag : ∀ i, mean (fun x => a x i * signBit S x i) = e i)
    (sq : ∀ i, mean (fun x => (a x i)^2) = e i - (e i)^2)
    (orth : ∀ i j, i ≠ j → mean (fun x => a x i * a x j) = 0)
    (tri : ∀ i j, i ≠ j → mean (fun x => a x i * signBit S x j) *
      mean (fun x => a x j * signBit S x i) = 0) :
    mean (fun z : Ω × Ω => (innov S a z.1 z.2)^2) = 2 * ∑ i, e i := by
  let C (z : Ω × Ω) (i : I) := a z.1 i * signBit S z.2 i + a z.2 i * signBit S z.1 i
  have pair (i j : I) :
      mean (fun z => C z i * C z j) =
        2 * (mean (fun x => a x i * a x j) * mean (fun x => signBit S x i * signBit S x j)) +
        2 * (mean (fun x => a x i * signBit S x j) * mean (fun x => a x j * signBit S x i)) :=
    innov_pair (fun x => a x i) (fun x => signBit S x i)
      (fun x => a x j) (fun x => signBit S x j)
  change mean (fun z : Ω × Ω => (∑ i, C z i)^2) = _
  simp only [pow_two, sum_mul]
  simp only [mul_sum]
  rw [mean_sum (fun z i => ∑ j, C z i * C z j)]
  apply sum_congr rfl
  intro i _
  rw [mean_sum (fun z j => C z i * C z j), sum_eq_single i]
  · rw [pair, diag]
    have ha : mean (fun x => a x i * a x i) = e i - (e i)^2 := by
      simpa only [pow_two] using sq i
    have hb : mean (fun x => signBit S x i * signBit S x i) = 1 := by
      simp only [← pow_two, signBit_sq, mean_const]
    rw [ha, hb]
    ring
  · intro j _ hji
    rw [pair, orth i j (Ne.symm hji), tri i j (Ne.symm hji)]
    ring
  · simp

/-- For this normalized test the mean square equals the trace,
so only a single trace correction remains. -/
theorem innov_dim (S : Ω → Finset I) (a : Ω → I → ℝ) (e : I → ℝ)
    (diag : ∀ i, mean (fun x => a x i * signBit S x i) = e i)
    (sq : ∀ i, mean (fun x => (a x i)^2) = e i - (e i)^2)
    (orth : ∀ i j, i ≠ j → mean (fun x => a x i * a x j) = 0)
    (tri : ∀ i j, i ≠ j → mean (fun x => a x i * signBit S x j) *
      mean (fun x => a x j * signBit S x i) = 0) :
    dimension I (innov S a) = (Fintype.card I : ℝ) + 1 - 2 * ∑ i, e i := by
  rw [dimension, innov_trace S a e diag, innov_square S a e diag sq orth tri]
  ring

end
end BlockBound
