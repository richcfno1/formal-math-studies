import Basis

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def b (m j : ℕ) : ℚ :=
  if j=m then (if m=0 then 2 else 5/2)
  else ∑ r ∈ Ico j (m+2), (r.choose j:ℚ) * a m r

theorem p_degree (m : ℕ) : (P m).natDegree ≤ m+1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [mem_range] at hi
  exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow];omega)

theorem top_a (m : ℕ) : a m (m+1)=((m:ℚ)+1)⁻¹ := by
  simp [a,bernoulli'_zero,one_div]

theorem next_a (h : m≠0) : a m m=1/2 := by
  rw [a,ite_eq_right h,show m+1-m=1 by omega,bernoulli'_one,Nat.choose_succ_self_right]
  push_cast
  field_simp

theorem shift_coeff (h : j≤m+1) :
    (taylor 1 (P m)).coeff j = ∑ r ∈ Ico j (m+2), (r.choose j:ℚ)*a m r := by
  rw [P,map_sum,finsetSum_coeff,sum_Ico_eq_sub _ (by omega)]
  have u : (∑ r ∈ range j,(r.choose j:ℚ)*a m r)=0 := by
    apply sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [u,sub_zero]
  apply sum_congr rfl
  intro i _
  rw [map_smul,taylor_X_pow,map_one,smul_eq_C_mul,coeff_C_mul,coeff_X_add_one_pow,mul_comm]

theorem b_coeff (h : j≤m+1) : (D (P m)).coeff j = b m j := by
  rw [action,coeff_add,shift_coeff h,coeff_X_pow,b]
  by_cases d : j=m
  · subst j
    rw [sum_Ico_succ_top (by omega : m≤m+1),Nat.Ico_succ_singleton,sum_singleton,top_a]
    by_cases e : m=0
    · subst m
      norm_num [a]
    rw [next_a e,ite_eq_right e]
    simp only [Nat.choose_self,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one,
      ite_true]
    field_simp
    ring
  rw [ite_eq_right d,ite_eq_right d,add_zero]

theorem b_top (m : ℕ) : b m (m+1)=((m:ℚ)+1)⁻¹ := by
  rw [b,ite_eq_right (by omega),Nat.Ico_succ_singleton,sum_singleton,top_a]
  simp

theorem row (m : ℕ) :
    D (P m)= (∑ j ∈ range (m+1),b m j • X^j) + ((m:ℚ)+1)⁻¹ • X^(m+1) := by
  have g : (D (P m)).natDegree ≤ m+1 := by
    rw [action]
    exact natDegree_add_le_of_degree_le (by rw [natDegree_taylor];exact p_degree m)
      (by rw [natDegree_X_pow];omega)
  conv => lhs;rw [as_sum_range_C_mul_X_pow' (D (P m)) (show (D (P m)).natDegree<m+2 by omega)]
  rw [sum_range_succ,b_coeff le_rfl,b_top,← smul_eq_C_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [b_coeff (Nat.le_of_lt (mem_range.mp hj)),smul_eq_C_mul]

end
end Ledin
