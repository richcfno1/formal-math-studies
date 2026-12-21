import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A trace estimate from one family of test vectors -/

namespace BlockBound

open Finset

/-- In coordinates, the kernel built from an orthonormal basis reproduces
every vector of its subspace. -/
theorem reproduce {Ω J : Type} [Fintype Ω] [Fintype J]
    {U : Submodule ℝ (EuclideanSpace ℝ Ω)} (b : OrthonormalBasis J ℝ U)
    (v : U) (x : Ω) :
    (∑ y, (∑ j, (b j).val x * (b j).val y) * v.val y) = v.val x := by
  let e : U →ₗ[ℝ] ℝ := (PiLp.projₗ 2 (fun _ : Ω => ℝ) x).comp U.subtype
  have hv := congrArg e (b.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner,
    PiLp.inner_apply, Real.inner_apply] at hv
  simp only [sum_mul]
  rw [sum_comm]
  refine Eq.trans ?_ hv
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  rw [mul_assoc, mul_comm]
  rfl

/-- The projector onto the span of a list of vectors has squared Frobenius
norm at most the length of the list, including in the dependent case. -/
theorem projector {Ω J : Type} [Fintype Ω] [Fintype J] (f : J → Ω → ℝ) :
    ∃ P : Ω → Ω → ℝ, (∀ x y, P x y = P y x) ∧
      (∀ j x, (∑ y, P x y * f j y) = f j x) ∧
      (∑ x, ∑ y, (P x y)^2) ≤ (Fintype.card J : ℝ) := by
  let g : J → EuclideanSpace ℝ Ω := fun j => WithLp.toLp 2 (f j)
  let U := Submodule.span ℝ (Set.range g)
  let b := stdOrthonormalBasis ℝ U
  let P : Ω → Ω → ℝ := fun x y => ∑ j, (b j).val x * (b j).val y
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x y
    exact sum_congr rfl fun j _ => mul_comm _ _
  · intro j x
    have hj : g j ∈ U := Submodule.subset_span (Set.mem_range_self j)
    exact reproduce b ⟨g j, hj⟩ x
  have hrow (x : Ω) : (∑ y, (P x y)^2) = ∑ j, (b j).val x * (b j).val x := by
    calc
      _ = ∑ y, ∑ j, (b j).val x * (P x y * (b j).val y) := by
        apply sum_congr rfl
        intro y _
        rw [pow_two]
        change (∑ j, (b j).val x * (b j).val y) * P x y = _
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by rw [mul_assoc, mul_comm (P x y)]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← mul_sum, show (∑ y, P x y * (b j).val y) = (b j).val x from reproduce b (b j) x]
  have hunit (j : Fin (Module.finrank ℝ U)) :
      (∑ x, (b j).val x * (b j).val x) = 1 := by
    simpa only [Submodule.coe_inner, PiLp.inner_apply, Real.inner_apply, ite_true, eq_self]
      using b.inner_eq_ite j j
  have hdim : Module.finrank ℝ U ≤ Fintype.card J := finrank_range_le_card g
  simp_rw [hrow]
  rw [sum_comm]
  simp only [hunit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr hdim

/-- A kernel fixing the columns of B contracts a mixed term to its diagonal sum. -/
theorem contract {Ω I : Type} [Fintype Ω] [Fintype I]
    (P : Ω → Ω → ℝ) (W B : Ω → I → ℝ)
    (fixB : ∀ x i, (∑ y, P x y * B y i) = B x i) :
    (∑ x, ∑ y, P x y * ∑ i, W x i * B y i) = ∑ x, ∑ i, W x i * B x i := by
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ y, W x i * (P x y * B y i) := sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ = _ := by rw [← mul_sum, fixB]

end BlockBound
