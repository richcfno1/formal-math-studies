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

/-- Only the span of the constant vector and the B columns is needed.
The two orderings of each mixed term have the same contraction. -/
theorem support_rank {Ω I : Type} [Fintype Ω] [Fintype I]
    (L : ℝ) (W B : Ω → I → ℝ) (R : Ω → Ω → ℝ)
    (eq : ∀ x y, R x y = L - (∑ i, W x i * B y i) - (∑ i, W y i * B x i))
    (diag : ∀ x, R x x = L) :
    ((Fintype.card Ω : ℝ) * L)^2 ≤
      ((Fintype.card I : ℝ) + 1) * ∑ x, ∑ y, (R x y)^2 := by
  let f : Option I → Ω → ℝ
    | none => fun _ => L
    | some i => fun x => B x i
  obtain ⟨P, symm, fixf, hp⟩ := projector f
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hp
  have hL (x : Ω) : (∑ y, P x y * L) = L := fixf none x
  have hterm := contract P W B (fun x i => fixf (some i) x)
  have hrev : (∑ x, ∑ y, P x y * ∑ i, W y i * B x i) =
      ∑ x, ∑ i, W x i * B x i := by
    rw [sum_comm]
    refine Eq.trans ?_ hterm
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [symm y x]
  have htrace : (∑ x, ∑ y, P x y * R x y) = (Fintype.card Ω : ℝ) * L := by
    calc
      _ = ∑ x, R x x := by
        simp only [eq, mul_sub, sum_sub_distrib, hL, hterm, hrev]
      _ = _ := by simp only [diag, sum_const, card_univ, nsmul_eq_mul]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Ω × Ω))
    (fun z => P z.1 z.2) (fun z => R z.1 z.2)
  simp only [Fintype.sum_prod_type, htrace] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hp
    (sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg (R x y)))

end BlockBound
