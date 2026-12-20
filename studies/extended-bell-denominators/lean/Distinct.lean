import Decode

noncomputable section
namespace ExtendedBell
open Finset


open Polynomial

def linear (a : ℕ) : Polynomial ℚ := 1 + C ((a:ℚ)+1)⁻¹ * X
def curve (K : Params) := (K.map linear).prod

variable {K L : Params} {a b n : ℕ}

theorem curve_cons (a : ℕ) (K : Params) :
    curve (a ::ₘ K) = linear a * curve K := by simp [curve]

theorem at_nat (K : Params) (n : ℕ) :
    (curve K).eval (n:ℚ) * (Q K n:ℚ) * (Q K 1:ℚ) = (Q K (n+1):ℚ) := by
  induction K using Multiset.induction_on with
  | empty => simp [curve,Q_empty]
  | cons a K ih =>
    rw [curve_cons,eval_mul,Q_cons,Q_cons,Q_cons,Nat.ascFactorial_succ,
      Nat.ascFactorial_zero,add_zero,mul_one,Nat.ascFactorial_succ]
    simp only [linear,eval_add,eval_mul,eval_X,eval_C,eval_one]
    push_cast
    rw [← ih]
    field_simp

theorem at_V (K : Params) (n : ℕ) : (curve K).eval (n:ℚ) * V K n = V K (n+1) := by
  have := Q_pos K 1
  rw [V,V,pow_succ,← at_nat K n]
  field_simp

theorem curve_eq (h : V K = V L) : curve K = curve L := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨n,rfl⟩
  change (curve K).eval (n:ℚ) = (curve L).eval (n:ℚ)
  apply mul_right_cancel₀ (V_pos K n).ne'
  rw [at_V,h,at_V]

theorem root_test (a b : ℕ) : (linear b).eval (-((a:ℚ)+1)) = 0 ↔ a=b := by
  simp only [linear,eval_add,eval_one,eval_mul,eval_C,eval_X]
  constructor
  · intro h
    field_simp at h
    exact_mod_cast (show (a:ℚ)=b by linarith)
  rintro rfl
  field_simp
  ring

theorem root_iff (a : ℕ) (K : Params) : (curve K).eval (-((a:ℚ)+1)) = 0 ↔ a ∈ K := by
  induction K using Multiset.induction_on with
  | empty => simp [curve]
  | cons b K ih =>
    rw [curve_cons,eval_mul,mul_eq_zero,root_test,ih,Multiset.mem_cons]

theorem linear_ne (a : ℕ) : linear a ≠ 0 := by
  intro e
  have t : (linear a).eval 0 = 1 := by simp [linear]
  rw [e,eval_zero] at t
  exact zero_ne_one t

theorem curve_inj (h : curve K = curve L) : K = L := by
  induction K using Multiset.induction_on generalizing L with
  | empty =>
    by_contra a
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm a)
    rw [← root_iff,← h,root_iff] at hb
    exact Multiset.notMem_zero _ hb
  | cons a K ih =>
    have u : a ∈ L := by rw [← root_iff,← h,root_iff]; simp
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem u
    rw [curve_cons,curve_cons] at h
    rw [ih (mul_left_cancel₀ (linear_ne _) h)]

theorem distinct : Function.Injective B := fun _ _ h => curve_inj (curve_eq (determines h))

end ExtendedBell
