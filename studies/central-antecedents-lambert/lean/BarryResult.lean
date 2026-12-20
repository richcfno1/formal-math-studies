import Coefficients
import Lambert
import Classification

noncomputable section
namespace Barry
open PowerSeries

/-- Both substitutions implement the same linear functional for each n. -/
theorem transfer (F : Series) (n : ℕ) :
    coeff n ((J ⟪⟫ tree)^n * (F ⟪⟫ tree)) =
      coeff n (((cat⁻¹)^2)^n * (cat * (F ⟪⟫ (cat-1)))) := by
  have hs := cat_inverse.diagonal ((1+X)*F) n
  rw [V_ev,ev_mul cat_inv_cc,ev_add cat_inv_cc,ev_one cat_inv_cc,ev_X cat_inv_cc,
    add_sub_cancel,← mul_assoc (jac V),V_jac] at hs
  rw [tree_inverse.diagonal,J_jac,hs]

theorem shifted_transfer (k n : ℕ) :
    coeff n (((cat⁻¹)^2)^n * (cat*cat^k)) =
      coeff n ((divide (-X) (W ⟪⟫ (-X)))^n * (1-W ⟪⟫ (-X))^k) ∧
    coeff n ((divide (-X) (W ⟪⟫ (-X)))^n * (1-W ⟪⟫ (-X))^k) = ballot k n := by
  have h := quotient_witness 0
  rw [pow_zero,pow_zero,mul_one,mul_one] at h
  have ht := transfer ((1+X)^k) n
  have hd := tree_inverse.diagonal ((1+X)^k) n
  rw [ev_pow cat_inv_cc,ev_add cat_inv_cc,ev_one cat_inv_cc,ev_X cat_inv_cc,
    add_sub_cancel] at ht
  rw [J_jac,ballot_coeff] at hd
  rw [ev_pow tree_inverse.zero,ev_add tree_inverse.zero,ev_one tree_inverse.zero,
    ev_X tree_inverse.zero] at ht hd
  rw [divide_eq W_neg_ne h,W_neg,sub_neg_eq_add]
  exact ⟨ht.symm,hd⟩

theorem conjecture14 (m n : ℕ) :
    coeff n (g m) = coeff n ((antecedent m)^n) :=
  (catalan_diagonal m n).trans (lambert_diagonal m n).symm

theorem barry_central (m : ℕ) : central (antecedent m) = g m :=
  PowerSeries.ext fun n => (central_coeff _ n).trans (conjecture14 m n).symm

theorem barry_unique (m : ℕ) {A : Series} (h : constantCoeff A = 1)
    (he : central A = g m) : A = antecedent m :=
  central_injective (by rw [h];exact one_ne_zero) (h.trans (antecedent_cc _).symm)
    (he.trans (barry_central _).symm)

theorem choose_two (k : ℕ) : 2 * (k.choose 2:ℚ) = k * (k-1:ℚ) := by
  cases k with
  | zero => norm_num
  | succ n =>
    have h := congrArg Nat.cast (Nat.choose_succ_right_eq (n+1) 1) (α:=ℕ) (β:=ℚ)
    rw [Nat.choose_one_right,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_mul] at h
    norm_num at h ⊢
    linear_combination h

theorem barry_not_geometric (m : ℕ) :
    coeff 2 (g m) ≠ (coeff 1 (g m))^2 := by
  rw [catalan_diagonal,catalan_diagonal,ballot_coeff,ballot_coeff,ballot,ballot]
  norm_num
  intro h
  have hc := choose_two (m*2)
  rw [Nat.cast_mul] at hc
  norm_num at hc
  have hm : (m:ℚ)^2 - m = 1 := by linarith only [h,hc]
  by_cases h2 : 2 ≤ m
  · have h' : 2 ≤ (m:ℚ) := by exact_mod_cast h2
    nlinarith
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> norm_num at hm

theorem barry_nonzero (m : ℕ) {A : Series} (h : central A = g m) :
    constantCoeff A ≠ 0 := by
  intro hz
  have h1 := (nonunit_classification hz).mp h 1
  have h2 := (nonunit_classification hz).mp h 2
  apply barry_not_geometric m
  rw [h1,h2,pow_one]

theorem barry_classification (m : ℕ) (a : ℚ) :
    (∃! A, constantCoeff A = a ∧ central A = g m) ↔ a ≠ 0 := by
  constructor
  · rintro ⟨A,⟨rfl,h⟩,_⟩
    exact barry_nonzero m h
  · intro ha
    apply (unit_classification ha).mpr
    rw [← barry_central m,central_cc]

end Barry
