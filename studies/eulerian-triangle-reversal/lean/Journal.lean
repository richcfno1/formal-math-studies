import Regimes
open PowerSeries Finset
namespace EulerGamma
noncomputable section

def egf (f : ℕ → ℝ) : Series := PowerSeries.mk fun n => f n / n.factorial

theorem recover (F : Series) : egf (row F) = F := by
  ext n
  rw [egf,coeff_mk,row,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]

def input (r t : ℝ) := egf fun n => evaluate n (source r n) 1 t
def output (r t : ℝ) := egf fun n => evaluate n (transformed r n) 1 t

theorem input_eq (r t : ℝ) : input r t = P r 1 t := by
  unfold input
  simp only [sourceEval]
  exact recover _

theorem agrees (r : ℝ) (n : ℕ) (t : ℝ) :
    evaluate n (transformed r n) 1 t = row (B r 1 t) n := by
  rw [← resultEval]
  apply sum_congr rfl
  intro i hi
  rw [transformedEntry r n i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem output_eq (r t : ℝ) : output r t = B r 1 t := by
  unfold output
  simp only [agrees]
  exact recover _

theorem originalGF (r t : ℝ) {m : ℕ} (hm : r+1 = m) :
    input r t * (C t-E (t-1))^m = C (t-1)^m * E (r*(t-1)) := by
  have h := rawD t 1
  rw [map_one,one_mul] at h
  rw [input_eq,P,hm,← h,mul_pow]
  linear_combination (C (t-1)^m * E (r*(t-1))) * natPower (constD t 1) m

theorem finalGF (r t : ℝ) {m : ℕ} (hm : r+1 = m) :
    output r t * (1-C t*E (1-t))^m = C (1-t)^m * E (1-r*t) := by
  have h := rawD 1 t
  rw [map_one] at h
  rw [output_eq,B,hm,← h,mul_pow]
  linear_combination (C (1-t)^m * E (1-r*t)) * natPower (constD 1 t) m

theorem diagonalD : D 1 1 = 1-X := by
  have h : A 0 = X := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      cases n with
      | zero => simp [A]
      | succ n => simp [A,coeff_X]
  simp [D,h]

theorem atOne (r : ℝ) : output r 1 = E (1-r) * invPow (1-X) (r+1) := by
  rw [output_eq,B,diagonalD,mul_one]

def PascalLike (a : ℕ → Vector) :=
  ∀ n, a n 0 = 1 ∧ a n n = 1 ∧ ∀ i ≤ n, a n i = a n (n-i)

theorem pascal (r : ℝ) : PascalLike (transformed r) := by
  intro n
  rw [transformedEntry r n 0 (by omega),transformedEntry r n n le_rfl]
  refine ⟨(edges r n).1,(edges r n).2,fun i hi => ?_⟩
  rw [transformedEntry _ _ _ hi,transformedEntry _ _ _ (Nat.sub_le _ _),reflected _ _ _ hi]

def Prediction (r : ℝ) : Prop :=
  PascalLike (transformed r) ∧ ∀ t, output r t =
    E (1-r*t) * invPow (1-C t*A (1-t)) (r+1)

theorem barry (r : ℝ) : Prediction r := ⟨pascal r,output_eq r⟩

theorem triangular (r : ℝ) (n i : ℕ) (hi : n < i) : transformed r n i = 0 := by
  apply sum_eq_zero
  intro k hk
  have := mem_range.mp hk
  simp [show ¬i ≤ k by omega]

theorem pascalGamma (n j : ℕ) (h : 0 < j) : G (-1) n 0 j = 0 := by
  induction n with
  | zero => simp [G,h.ne']
  | succ n ih =>
    rw [G]
    simp [h.ne',ih]

theorem pascalEntry (n i : ℕ) (hi : i ≤ n) : transformed (-1) n i = n.choose i := by
  rw [transformedEntry _ _ _ hi,explicitEntry _ _ _ hi,sum_range_succ']
  simp [piece,first,pascalGamma _ _ (Nat.succ_pos _)]

end
end EulerGamma
