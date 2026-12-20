import Series

namespace Quadrant
noncomputable section
open Polynomial Finset
variable {i j n l s : ℕ} {r : Bool}

theorem cross_high (l s : ℕ) (hs : 2 ≤ s) :
    (cross (A l) (A 0) s).coeff (s-1) = 0 := by
  rw [cross,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt natDegree_mul_le ?_
  have := a_bound l i
  have := a_bound 0 (s-1-i)
  omega

theorem high (l s : ℕ) (hs : 2 ≤ s) :
    (A l s).coeff (s-1) = catalan l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero =>
      rw [a_zero,catalan_zero]
      have h := base_high (s-1)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h
    | succ l =>
      rw [a_step,coeff_add,cross_high _ _ hs,add_zero,finsetSum_coeff,cat]
      refine sum_congr rfl ?_
      intro i _
      rw [coeff_natCast_mul,ih _ (by omega),Nat.cast_id]

theorem cross_next (l s : ℕ) (hs : 3 ≤ s) :
    (cross (A l) (A 0) s).coeff (s-2) = 2*catalan l := by
  let t (i : ℕ) := (A l i * A 0 (s-1-i)).coeff (s-2)
  have b : s-1-1=s-2 := by omega
  have top (m : ℕ) : (A m (s-1)).coeff (s-2) = catalan m := by
    simpa only [b] using high m (s-1) (by omega)
  have first : t 0 = catalan l := by
    unfold t
    rw [Nat.sub_zero,a_small,coeff_natCast_mul,top,catalan_zero,mul_one,Nat.cast_id]
  have last : t (s-1) = catalan l := by
    unfold t
    rw [Nat.sub_self,a_small,catalan_zero,Nat.cast_one,mul_one,top]
  have mid (i : ℕ) (hi : i ∈ range (s-1)) (e : i ≠ 0) : t i = 0 := by
    rw [mem_range] at hi
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le ?_)
    have := a_bound l i
    have := a_bound 0 (s-1-i)
    omega
  rw [cross,finsetSum_coeff]
  change ∑ i ∈ range s, t i = _
  have eq : range s = range (s-1+1) := by rw [Nat.sub_add_cancel (by omega)]
  rw [eq,sum_range_succ,last,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) mid,first]
  omega


theorem next_balance (l s : ℕ) (hs : 3 ≤ s) :
    (A l s).coeff (s-2) + 2*catalan l = catalan l*s.choose 2 + 2*catalan (l+1) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero =>
      have h := base_next (s-2)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [a_zero,h,catalan_zero,catalan_one,one_mul]
    | succ l =>
      let w (i : ℕ) := (A (l-i) s).coeff (s-2)
      let V := ∑ i ∈ range (l+1), catalan i * catalan (l-i+1)
      have u : catalan (l+2) = V + catalan (l+1) := by
        rw [cat (l+1),sum_range_succ,Nat.sub_self,catalan_zero,mul_one]
        unfold V
        refine congrArg (· + catalan (l+1)) (sum_congr rfl ?_)
        intro i hi
        rw [show l+1-i=l-i+1 by simp only [mem_range] at hi; omega]
      have e : (∑ i ∈ range (l+1), catalan i*w i) + 2*catalan (l+1) =
          catalan (l+1)*s.choose 2 + 2*V := by
        unfold V
        rw [cat l,mul_sum,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold w
        have t := congrArg (catalan i * ·) (ih (l-i) (by omega))
        simpa only [mul_add,mul_assoc,mul_left_comm,mul_comm] using t
      rw [a_step,coeff_add,cross_next _ _ hs,finsetSum_coeff,u]
      simp only [coeff_natCast_mul,Nat.cast_id]
      unfold w at e
      omega

theorem closed (l s : ℕ) (hs : 3 ≤ s) :
    (A l s).coeff (s-2) = catalan l*s.choose 2 + 2*(catalan (l+1)-catalan l) := by
  have t := next_balance l s hs
  have e : catalan l ≤ catalan (l+1) := by
    rw [cat l]
    have q := single_le_sum (f:=fun i => catalan i * catalan (l-i))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self l))
    simpa only [Nat.sub_self,catalan_zero,mul_one] using q
  omega

end
end Quadrant
