import Mirror

noncomputable section
namespace Leaf
open Polynomial Finset

theorem average (k : ℕ) :
    ∑ a ∈ range (2^k), Q k a = (2^k : ℕ) • numerator k := by
  simpa [S,nsmul_eq_mul] using numerator_spec k

theorem span_bound (k : ℕ) : (numerator k).natDegree ≤ span k := by
  have e := natDegree_sum_le_of_forall_le (range (2^k)) (Q k) (fun a _ => (Q_sign k a).1)
  rw [average,natDegree_smul _ (show (2^k:ℕ) ≠ 0 by positivity)] at e
  exact e

theorem mirror_average (k : ℕ) :
    ∑ a ∈ range (2^k), reflect (span k) (Q k a) =
    (2^k:ℕ) • reflect (span k) (numerator k) := by
  simp_rw [← reflAdd_apply]
  rw [← map_sum,average,map_nsmul]

theorem corrected (k : ℕ) :
    numerator (k+1) - reflect (span (k+1)) (numerator (k+1)) = T (k+1) := by
  apply smul_right_injective ℤ[X] (show (2^(k+1):ℕ) ≠ 0 by positivity)
  change (2^(k+1):ℕ) • (_-_) = _
  rw [smul_sub,← average,← mirror_average,← sum_sub_distrib,sum_double]
  simp only [Q_even_mirror,sub_self,Q_odd,(T_sign k).2,sum_const_zero,zero_add,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem T_unit (k : ℕ) : (T k).coeff 0 = 1 := by
  induction k with
  | zero => simp [T_zero]
  | succ k ih =>
    rw [coeff_zero_eq_eval_zero,T_step,eval_mul,eval_sub,eval_pow,eval_pow,eval_one,
      eval_X,zero_pow (by positivity), ← coeff_zero_eq_eval_zero,ih]
    simp

theorem Q_unit (k a : ℕ) : (Q k a).coeff 0 = 1 := by
  induction k generalizing a with
  | zero => simp [Q]
  | succ k ih =>
    rw [Q]
    split
    · rw [coeff_zero_eq_eval_zero,B,eval_mul,eval_add,eval_pow,eval_pow,eval_one,
        eval_X,zero_pow (by positivity),← coeff_zero_eq_eval_zero,ih]
      simp
    exact T_unit _

theorem scaled_coeff (k i : ℕ) :
    ∑ a ∈ range (2^k), (Q k a).coeff i = (2:ℤ)^k * (numerator k).coeff i := by
  rw [← finsetSum_coeff,average,AddMonoidAlgebra.coeff_smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem num_unit (k : ℕ) : (numerator k).coeff 0 = 1 := by
  apply mul_left_cancel₀ (show (2:ℤ)^k ≠ 0 by positivity)
  rw [← scaled_coeff]
  simp [Q_unit]

theorem product_first (p q : ℤ[X]) (u : p.coeff 0 = 1) (v : q.coeff 0 = 1) :
    (p*q).coeff 1 = p.coeff 1 + q.coeff 1 := by
  rw [coeff_mul,show antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by decide]
  simp [u,v,add_comm]

theorem square_first (p : ℤ[X]) (u : p.coeff 0 = 1) :
    (p^2).coeff 1 = 2*p.coeff 1 := by rw [sq,product_first p p u u,two_mul]

theorem B_const (k : ℕ) : (B k).coeff 0 = 1 := by
  simp [B,coeff_X_pow,show 0 ≠ (2:ℕ)^k by positivity]

theorem T_first (k : ℕ) :
    (T (k+1)).coeff 1 = 2*(T k).coeff 1 - (if 1 = 2^k then 1 else 0) := by
  have u : (1-X^(2^k) : ℤ[X]).coeff 0 = 1 := by
    simp [coeff_X_pow,show 0 ≠ (2:ℕ)^k by positivity]
  have v : (T k ^2).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,T_unit,one_pow]
  rw [T_step,product_first _ _ u v,square_first _ (T_unit k),coeff_sub,coeff_X_pow]
  simp [coeff_one]
  ring

theorem Q_first (k j : ℕ) : (Q (k+1) (2*j)).coeff 1 =
    2*(Q k j).coeff 1 + (if 1 = 2^k then 1 else 0) := by
  have v : (Q k j ^2).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,Q_unit,one_pow]
  rw [Q_even,product_first _ _ (B_const k) v,square_first _ (Q_unit k j),B,coeff_add,coeff_X_pow]
  simp [coeff_one,add_comm]
end Leaf
