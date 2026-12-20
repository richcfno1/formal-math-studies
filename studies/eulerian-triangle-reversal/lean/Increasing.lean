import ArrayEntries
open Finset
namespace EulerGamma
noncomputable section

def Rising (r : ℝ) := ∀ n i : ℕ, i < n/2 → result r n i < result r n (i+1)
def Positive (r : ℝ) := ∀ n i : ℕ, i ≤ n → 0 < result r n i

theorem binomStrict (n i : ℕ) (hi : i < n/2) : n.choose i < n.choose (i+1) := by
  by_contra! h
  have hl := Nat.mul_le_mul_right (i+1) h
  rw [Nat.choose_succ_right_eq] at hl
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (show i+1 < n-i by omega)
    (Nat.choose_pos (show i ≤ n by omega)))) hl

theorem rise {r : ℝ} (hr : -1 ≤ r) : Rising r := by
  intro n i hi
  rw [explicitEntry _ _ _ (by omega),explicitEntry _ _ _ (by omega)]
  apply sum_lt_sum
  · intro j _
    unfold piece
    apply mul_le_mul_of_nonneg_left _ (nonneg hr _ _ _)
    by_cases h : j ≤ i
    · rw [ite_eq_left h,ite_eq_left (by omega : j ≤ i+1),
        show i+1-j = i-j+1 by omega]
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (n:=n-2*j) (r:=i-j) (by omega)
    rw [ite_eq_right h]
    split <;> positivity
  · refine ⟨0,by simp,?_⟩
    simp [piece,first,binomStrict n i hi]

theorem rowPositive {r : ℝ} (hr : -1 ≤ r) : Positive r := by
  intro n i hi
  have h : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
  exact h.trans_le (dominates hr n i hi)

theorem linearPath (r : ℝ) (n : ℕ) : G r n 1 0 = 2^n - 1 := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [G]
    norm_num [ih,first,pow_succ]
    ring

theorem gammaOne (r : ℝ) (n : ℕ) : G r n 0 1 = (1+r)*(2^n-1-n) := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [G]
    norm_num [ih,linearPath,pow_succ]
    ring

theorem second (r : ℝ) (n : ℕ) (h : 1 ≤ n) :
    result r n 1 = n + (1+r)*(2^n-1-n) := by
  rw [explicitEntry r n 1 h]
  have hu : (range 2) ⊆ range (n+1) := range_mono (by omega)
  have he : (∑ j ∈ range 2, piece r n 1 j) = ∑ j ∈ range (n+1), piece r n 1 j := by
    apply sum_subset hu
    intro j _ hj
    rw [mem_range] at hj
    simp [piece,show ¬j ≤ 1 by omega]
  rw [← he]
  norm_num [sum_range_succ,piece,first,gammaOne]

end
end EulerGamma
