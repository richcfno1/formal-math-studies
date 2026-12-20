import Coefficients
open Finset
namespace EulerGamma
noncomputable section

theorem polyCoeff (n i : ℕ) (c : Vector) :
    (polynomial n c).coeff i = if i ≤ n then c i else 0 := by
  by_cases h : i ≤ n
  · rw [coefficient h,ite_eq_left h]
  · simp [polynomial,h,show ¬i < n+1 by omega]

def transformed (r : ℝ) (n i : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ)*(1-r)^(n-k) *
    (if i ≤ k then source r k (k-i) else 0)

theorem transformedPoly (r : ℝ) (n : ℕ) :
    polynomial n (result r n) =
    ∑ k ∈ range (n+1), Polynomial.C ((n.choose k:ℝ)*(1-r)^(n-k)) *
      polynomial k (rev k (source r k)) := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_finsetSum,evalPoly,resultEval,← homogeneousTransform]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,evalPoly,reverse_eval,sourceEval,mulE,mul_one]

theorem transformedEntry (r : ℝ) (n i : ℕ) (hi : i ≤ n) :
    transformed r n i = result r n i := by
  rw [← coefficient hi (result r n),transformedPoly,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,polyCoeff,rev,transformed]

theorem expansionPoly (r : ℝ) (n : ℕ) :
    polynomial n (result r n) =
    ∑ j ∈ range (n+1), Polynomial.C (G r n 0 j) *
      (Polynomial.X^j * (1+Polynomial.X)^(n-2*j)) := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_finsetSum,evalPoly,resultEval,moments,gammaExpansion]
  simp [S,cell,Polynomial.eval_mul,Polynomial.eval_pow,mul_assoc]

def piece (r : ℝ) (n i j : ℕ) :=
  G r n 0 j * (if j ≤ i then ((n-2*j).choose (i-j) : ℝ) else 0)

theorem explicitEntry (r : ℝ) (n i : ℕ) (hi : i ≤ n) :
    result r n i = ∑ j ∈ range (n+1), piece r n i j := by
  rw [← coefficient hi (result r n),expansionPoly,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',Polynomial.coeff_one_add_X_pow,piece]

theorem edges (r : ℝ) (n : ℕ) : result r n 0 = 1 ∧ result r n n = 1 := by
  have h : result r n 0 = 1 := by
    rw [explicitEntry r n 0 (by omega),sum_range_succ']
    simp [piece,first]
  exact ⟨h,by rw [reflected _ _ _ le_rfl,Nat.sub_self,h]⟩

theorem dominates {r : ℝ} (hr : -1 ≤ r) (n i : ℕ) (hi : i ≤ n) :
    (n.choose i : ℝ) ≤ result r n i := by
  rw [explicitEntry _ _ _ hi,sum_range_succ']
  have h : piece r n i 0 = n.choose i := by simp [piece,first]
  rw [h]
  apply le_add_of_nonneg_left
  exact sum_nonneg fun j _ => mul_nonneg (nonneg hr _ _ _) (by split <;> positivity)

theorem naturalEntry {r : ℝ} (hr : ∃ a : ℕ, r+1=a) (n i : ℕ) (hi : i ≤ n) :
    ∃ a : ℕ, result r n i = a := by
  rw [explicitEntry _ _ _ hi]
  have h (j : ℕ) : ∃ a : ℕ, piece r n i j = a := by
    obtain ⟨a,ha⟩ := integral r hr n 0 j
    unfold piece
    rw [ha]
    split
    · exact ⟨a*(n-2*j).choose (i-j),by push_cast; rfl⟩
    · exact ⟨0,by simp⟩
  choose a ha using h
  exact ⟨∑ j ∈ range (n+1), a j,by simp [ha]⟩

end
end EulerGamma
