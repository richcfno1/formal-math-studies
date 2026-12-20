import Degree

noncomputable section
namespace Leaf
open Polynomial Finset

variable {q : ℂ} {k : ℕ}

theorem T_root (k : ℕ) (e : aeval q (T k) = 0) : q^(2^k) = 1 := by
  induction k with
  | zero => simp [T_zero] at e
  | succ k ih =>
    rw [T_step,map_mul,map_sub,map_pow,map_pow,aeval_X,map_one] at e
    rw [pow_succ,pow_mul]
    have u : q^(2^k) = 1 := by
      obtain v|v := mul_eq_zero.mp e
      · exact (sub_eq_zero.mp v).symm
      exact ih (eq_zero_of_pow_eq_zero v)
    rw [u,one_pow]

theorem pole_iff (k : ℕ) : aeval q (D k) = 0 ↔ q^(2^k) = 1 := by
  rw [D,map_mul,map_sub,map_pow,aeval_X,map_one]
  exact ⟨fun e => (mul_eq_zero.mp e).elim (fun l => (sub_eq_zero.mp l).symm)
    (fun g => T_root k g),fun e => by rw [e,sub_self,zero_mul]⟩

theorem surviving (e : q^(2^k) = 1) : ∃ w : ℂ, w ≠ 0 ∧
    (∀ a, aeval q (Q k a) = 0 ∨ aeval q (Q k a) = w) ∧
      ∃ a ∈ range (2^k), aeval q (Q k a) = w := by
  induction k with
  | zero => exact ⟨1,one_ne_zero,fun _ => Or.inr (by simp [Q]),0,by simp,by simp [Q]⟩
  | succ k ih =>
    rw [pow_succ,pow_mul] at e
    rcases sq_eq_one_iff.mp e with l|l
    · obtain ⟨w,u,v,a,ha,g⟩ := ih l
      have t : aeval q (T (k+1)) = 0 := by
        rw [T_step,map_mul,map_sub,map_pow,map_one,aeval_X,l,sub_self,zero_mul]
      have b : aeval q (B k) = 2 := by
        rw [B,map_add,map_pow,map_one,aeval_X,l,one_add_one_eq_two]
      refine ⟨2*w^2,by exact mul_ne_zero (by norm_num) (pow_ne_zero _ u),?_,2*a,?_,?_⟩
      · intro j
        rw [Q]
        split
        · rw [map_mul,map_pow,b]
          rcases v (j/2) with u|u <;> simp [u]
        exact Or.inl t
      · rw [mem_range] at ha ⊢
        rw [pow_succ]; omega
      rw [Q_even,map_mul,map_pow,b,g]
    · have b : aeval q (B k) = 0 := by
        rw [B,map_add,map_pow,map_one,aeval_X,l,add_neg_cancel]
      have t : aeval q (T (k+1)) ≠ 0 := by
        rw [T_step,map_mul,map_sub,map_pow,map_pow,map_one,aeval_X,l]
        exact mul_ne_zero (by norm_num) (pow_ne_zero _ (fun e => by
          have y := T_root k e
          rw [l] at y
          norm_num at y))
      refine ⟨_,t,?_,1,mem_range.mpr (Nat.one_lt_pow (by omega) (by decide)),?_⟩
      · intro j
        rw [Q]
        split
        · exact Or.inl (by rw [map_mul,b,zero_mul])
        exact Or.inr rfl
      simp [Q]

theorem no_cancel (k : ℕ) (q : ℂ) (e : aeval q (D k) = 0) :
    aeval q (numerator k) ≠ 0 := by
  obtain ⟨w,u,v,a,ha,g⟩ := surviving ((pole_iff k).mp e)
  let A := (range (2^k)).filter (fun i => aeval q (Q k i) ≠ 0)
  have p : 0 < A.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,by rw [g]; exact u⟩⟩
  have t : (∑ i ∈ A, aeval q (Q k i)) = ↑A.card * w := by
    rw [← nsmul_eq_mul]
    exact sum_eq_card_nsmul (fun i hi => (v i).resolve_left (mem_filter.mp hi).2)
  intro h
  have f := average_eval k q
  rw [h,mul_zero] at f
  have z : (∑ i ∈ A, aeval q (Q k i)) = 0 := by
    exact (sum_filter_of_ne (fun _ _ l => l)).trans f
  rw [t] at z
  exact mul_ne_zero (by exact_mod_cast p.ne') u z

theorem disk (k : ℕ) (b : ‖q‖ < 1) : aeval q (D k) ≠ 0 := by
  intro t
  have u := congrArg norm ((pole_iff k).mp t)
  rw [norm_pow,norm_one] at u
  exact (pow_lt_one₀ (norm_nonneg _) b (show (2:ℕ)^k ≠ 0 by positivity)).ne u
end Leaf
