import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A second moment bound for balanced columns -/

namespace TracePower
open Finset

variable {Ω ι : Type} [Fintype Ω] [DecidableEq ι]

def mass (X : Ω → Finset ι) (A : Finset ι) : ℕ :=
  (Finset.univ.filter fun x => A ⊆ X x).card

def Balanced (X : Ω → Finset ι) : Prop :=
  ∀ i, 2 * mass X {i} = Fintype.card Ω

def PairBound (X : Ω → Finset ι) : Prop :=
  ∀ i j, i ≠ j → 4 * mass X {i,j} ≤ Fintype.card Ω

def sign (X : Ω → Finset ι) (i : ι) (x : Ω) : ℤ :=
  if i ∈ X x then 1 else -1

def score (X : Ω → Finset ι) (A : Finset ι) (x : Ω) : ℤ :=
  1 + ∑ i ∈ A, sign X i x

theorem total_mass (X : Ω → Finset ι) (A : Finset ι) :
    (∑ x : Ω, if A ⊆ X x then (1 : ℤ) else 0) = mass X A := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mass]

theorem sum_sign (X : Ω → Finset ι) (hb : Balanced X) (i : ι) :
    ∑ x : Ω, sign X i x = 0 := by
  have he (x : Ω) :
      sign X i x = 2 * (if {i} ⊆ X x then (1 : ℤ) else 0) - 1 := by
    by_cases h : i ∈ X x <;> simp [sign,h]
  have hi : 2 * (mass X {i} : ℤ) = Fintype.card Ω := by exact_mod_cast hb i
  simp only [he,sum_sub_distrib,← mul_sum,total_mass,hi,sum_const,card_univ,nsmul_eq_mul,
    mul_one,sub_self]

theorem sign_cross (X : Ω → Finset ι) (hb : Balanced X) (hp : PairBound X)
    (i j : ι) (hne : i ≠ j) :
    ∑ x : Ω, sign X i x * sign X j x ≤ 0 := by
  have he (x : Ω) :
      sign X i x * sign X j x =
        4 * (if {i,j} ⊆ X x then (1 : ℤ) else 0) - sign X i x - sign X j x - 1 := by
    by_cases h : i ∈ X x <;> by_cases h' : j ∈ X x <;>
      simp [sign,insert_subset_iff,h,h']
  have hij : 4 * (mass X {i,j} : ℤ) ≤ Fintype.card Ω := by exact_mod_cast hp i j hne
  simp only [he,sum_sub_distrib,← mul_sum,total_mass,sum_sign X hb,sum_const,card_univ,
    nsmul_eq_mul,mul_one,sub_zero]
  exact sub_nonpos.mpr hij

theorem score_cross (X : Ω → Finset ι) (hb : Balanced X) (hp : PairBound X)
    (A : Finset ι) (i : ι) (hi : i ∉ A) :
    ∑ x : Ω, sign X i x * score X A x ≤ 0 := by
  simp only [score, mul_add, mul_one, mul_sum, sum_add_distrib, sum_sign X hb, zero_add]
  rw [sum_comm]
  exact sum_nonpos fun j hj => sign_cross X hb hp i j (by rintro rfl; exact hi hj)

theorem score_second (X : Ω → Finset ι) (hb : Balanced X) (hp : PairBound X)
    (A : Finset ι) :
    ∑ x : Ω, (score X A x)^2 ≤ (Fintype.card Ω : ℤ) * (1 + A.card) := by
  induction A using Finset.induction_on with
  | empty => simp [score]
  | @insert i A hi ih =>
    have he (x : Ω) :
        (score X (insert i A) x)^2 =
          (score X A x)^2 + 2 * (sign X i x * score X A x) + 1 := by
      have hin : score X (insert i A) x = score X A x + sign X i x := by
        simp only [score, sum_insert hi]
        ring
      rw [hin]
      have hs : (sign X i x)^2 = 1 := by unfold sign; split <;> decide
      linarith only [hs]
    simp only [he, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, mul_one,
      card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [ih,score_cross X hb hp A i hi]

/-- The score is maximal on every row containing A. Bounding the square
of the score over all rows controls the number of such rows. -/
theorem moment (X : Ω → Finset ι) (hb : Balanced X) (hp : PairBound X)
    (A : Finset ι) :
    mass X A * (1 + A.card) ≤ Fintype.card Ω := by
  have h (x : Ω) :
      (if A ⊆ X x then (1 : ℤ) else 0) * (1 + (A.card : ℤ))^2 ≤ (score X A x)^2 := by
    by_cases hx : A ⊆ X x
    · have he : score X A x = 1 + (A.card : ℤ) := by
        have ht : ∀ i ∈ A, sign X i x = 1 := fun i hi => ite_eq_left (hx hi)
        rw [score, sum_congr rfl ht, sum_const, nsmul_eq_mul,mul_one]
      rw [he, ite_eq_left hx, one_mul]
    · rw [ite_eq_right hx, zero_mul]
      exact sq_nonneg _
  have hsum := (sum_le_sum (s := univ) (fun x _ => h x)).trans (score_second X hb hp A)
  rw [← sum_mul, total_mass, sq, ← mul_assoc] at hsum
  have ht : mass X A * (1 + A.card) * (1 + A.card) ≤ Fintype.card Ω * (1 + A.card) := by
    exact_mod_cast hsum
  exact Nat.le_of_mul_le_mul_right ht (by omega)

end TracePower
