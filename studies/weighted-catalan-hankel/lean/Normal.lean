import Pivot
import Weights

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

open Matrix

theorem tri_minor (d : ℕ → R) (n : ℕ) :
    (lastMinor (tri d (n+1))ᵀ).det = 1 := by
  rw [det_of_isLowerTriangular]
  · apply prod_eq_one
    intro i _
    simp [lastMinor,tri,entry,Function.swap,show i.val+1+1 ≠ i.val by omega]
  intro i j h
  have e : i.val < j.val := h
  simp [lastMinor,tri,entry,Function.swap,show j.val+1 ≠ i.val by omega,show j.val ≠ i.val by omega,
    show j.val+1+1 ≠ i.val by omega]

theorem normal_form (A B : R) (n : ℕ) :
    ∃ V W : Square R n, V.det = 1 ∧ W.det = 1 ∧
      V * hankel (transform (seed A B)) (n+1) * W = arrow (-U (2+B) n) n := by
  obtain ⟨P,Q,p,q,e⟩ := pivot_elimination _ (tri_minor (diagT A B) n)
  have r := moment_det A B n
  rw [determinant] at r
  rw [det_transpose,r] at e
  let L := lower A B (n+1)
  have h : L.det = 1 := determinant_lower A B _
  refine ⟨P * L.adjugate, Lᵀ.adjugate * Q, ?_,?_,?_⟩
  · rw [det_mul,p,det_adjugate,h,one_pow,mul_one]
  · rw [det_mul,q,det_adjugate,det_transpose,h,one_pow,mul_one]
  rw [factorization,transpose_mul]
  change (P * L.adjugate) * (L * ((tri _ _)ᵀ * Lᵀ)) * (Lᵀ.adjugate * Q) = _
  rw [← Matrix.mul_assoc (P * _) L, Matrix.mul_assoc P,adjugate_mul,h,one_smul,mul_one,
    ← Matrix.mul_assoc P,← Matrix.mul_assoc,Matrix.mul_assoc _ Lᵀ,mul_adjugate,
    det_transpose,h,one_smul,mul_one,e]

theorem weighted_form {K : Type*} [Field K] [CharZero K] (a b w : K) (n : ℕ) :
    ∃ V W : Square K n, V.det = 1 ∧ W.det = 1 ∧
      V * hankel (literal w (seed a b)) (n+1) * W =
        w • arrow (-U (2+w^2*b) n) n := by
  obtain ⟨V,W,v,z,g⟩ := normal_form (w*a) (w^2*b) n
  have e : hankel (literal w (seed a b)) (n+1) =
      w • hankel (transform (seed (w*a) (w^2*b))) (n+1) := by
    ext i j
    exact literal_seed a b w _
  refine ⟨V,W,v,z,?_⟩
  rw [e,Matrix.mul_smul, Matrix.smul_mul,g]

end CatalanHankel
