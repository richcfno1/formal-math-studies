import Mathlib.Analysis.Matrix.PosDef

/-! Simultaneous expansion of a positive Gram matrix and a real symmetric form.
The coordinates used below are the dual vectors `H vᵢ`. -/

open Matrix
open scoped RealInnerProductSpace

namespace Prony

variable {n : ℕ}

/-- A real symmetric pencil with positive denominator has a descending list of
eigenvalues. The same dual vectors expand both coefficient matrices. -/
theorem pencil_expansion (H B : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (hB : B.IsHermitian) :
    ∃ (x : Fin n → ℝ) (v : Fin n → Fin n → ℝ), Antitone x ∧
      (∀ i, B *ᵥ v i = x i • H *ᵥ v i) ∧
      (∀ i j, v i ⬝ᵥ H *ᵥ v j = if i = j then 1 else 0) ∧
      (∀ r s, H r s = ∑ i, (H *ᵥ v i) r * (H *ᵥ v i) s) ∧
      (∀ r s, B r s = ∑ i, (H *ᵥ v i) r * (x i * (H *ᵥ v i) s)) := by
  let _ : NormedAddCommGroup (Fin n → ℝ) := H.toNormedAddCommGroup hH
  let _ : SeminormedAddCommGroup (Fin n → ℝ) := H.toSeminormedAddCommGroup hH.posSemidef
  let _ : InnerProductSpace ℝ (Fin n → ℝ) := H.toInnerProductSpace hH.posSemidef
  let T := (H⁻¹ * B).mulVecLin
  have ht (w : Fin n → ℝ) : H *ᵥ T w = B *ᵥ w := by
    dsimp only [T, mulVecLin_apply]
    rw [mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH.isUnit), one_mul]
  have hip (z w : Fin n → ℝ) : ⟪z, w⟫ = z ⬝ᵥ H *ᵥ w := by
    change (H *ᵥ w) ⬝ᵥ star z = _
    rw [star_trivial, dotProduct_comm]
  have hBt : Bᵀ = B := by
    ext i j
    simpa only [transpose_apply, star_trivial] using hB.apply i j
  have hT : LinearMap.IsSymmetric (𝕜 := ℝ) (E := Fin n → ℝ) T := by
    intro z w
    rw [real_inner_comm w, hip, hip, ht, ht, dotProduct_mulVec,
      ← mulVec_transpose, hBt, dotProduct_comm]
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  let b := hT.eigenvectorBasis hn
  let x := hT.eigenvalues hn
  have hev (i : Fin n) : T (b i) = x i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.apply_eigenvectorBasis hn i
  refine ⟨x, b, hT.eigenvalues_antitone hn, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← ht, hev, mulVec_smul]
  · intro i j
    rw [← hip, b.inner_eq_ite]
  · intro r s
    have h := b.sum_inner_mul_inner (Pi.single r 1) (Pi.single s 1)
    simp_rw [real_inner_comm (Pi.single s 1) (b _), hip, single_dotProduct, one_mul] at h
    simpa only [mulVec, dotProduct_single, mul_one] using h.symm
  · intro r s
    have h := b.sum_inner_mul_inner (Pi.single r 1) (T (Pi.single s 1))
    have hdiag (i : Fin n) : ⟪b i, T (Pi.single s 1)⟫ = x i * (H *ᵥ b i) s := by
      rw [← hT (b i), hev, real_inner_smul_left, real_inner_comm, hip, single_dotProduct, one_mul]
    simp_rw [hdiag, hip, ht, single_dotProduct, one_mul] at h
    simpa only [mulVec, dotProduct_single, mul_one] using h.symm

end Prony
