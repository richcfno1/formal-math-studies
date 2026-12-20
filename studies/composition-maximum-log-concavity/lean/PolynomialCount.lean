import Parts
import Mathlib.Algebra.Polynomial.Coeff

namespace FixedParts

open Polynomial Finset

noncomputable section

def poly (q : ℕ) : Polynomial ℕ := ∑ i ∈ range q, X^i

def multinomial (n d q : ℕ) : ℕ := (poly q ^ n).coeff d

theorem sum_coeff (f : ℕ → Polynomial ℕ) (s : Finset ℕ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,coeff_add,ih]

theorem below_length (A : List ℕ) {x : ℤ} (h : x < A.length) : W A x = 0 := by
  induction A generalizing x with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at h
    exact counts_neg h _
  | cons u A ih =>
    rw [List.length_cons] at h
    rw [W,window]
    exact sum_eq_zero fun i _ => ih (by omega)

theorem coefficient (n d q : ℕ) :
    multinomial n d q = W (List.replicate n q) ((n:ℤ)+d) := by
  unfold multinomial
  induction n generalizing d with
  | zero =>
    rw [List.replicate_zero,W, pow_zero,coeff_one]
    simp
  | succ n ih =>
    rw [List.replicate_succ,W,window,pow_succ]
    conv_lhs => arg 1; rhs; unfold poly
    rw [mul_sum,sum_coeff]
    apply sum_congr rfl
    intro i _
    rw [coeff_mul_X_pow']
    split
    · unfold poly at ih
      rw [ih]
      congr 1
      omega
    · exact (below_length _ (by rw [List.length_replicate]; omega)).symm

theorem exact_polynomial (n d q : ℕ) :
    multinomial n d (q+1) - multinomial n d q = exactAt n (n+d) q := by
  rw [coefficient,coefficient,exactAt,bounded,bounded,Int.natCast_add]

theorem exact_compositions (n d q : ℕ) :
    multinomial n d (q+1) - multinomial n d q =
      (compositions n (n+d) (q+1)).card := by
  rw [exact_polynomial,exact_card]

end

end FixedParts
