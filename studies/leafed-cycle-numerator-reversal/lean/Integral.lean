import Clearing

noncomputable section
namespace Leaf
open Polynomial Finset

theorem precision (k t : ℕ) :
    (2:ℤ[X])^(k+t) ∣ S k t - 2^k * T k ^(2^t) := by
  induction k generalizing t with
  | zero =>
    simp [S,Q,T_zero]
  | succ k ih =>
    have u : (2:ℤ[X]) ∣ B k - (1-X^(2^k)) :=
      ⟨X^(2^k),by rw [B]; ring⟩
    have c := congr_power _ _ u t
    have d := dvd_mul_of_dvd_right (ih (t+1)) (B k ^ (2^t))
    have e := mul_dvd_mul (dvd_refl ((2:ℤ[X])^k))
      (dvd_mul_of_dvd_left c (T k ^(2^(t+1))))
    rw [← pow_add] at e
    rw [show k+1+t = k+(t+1) by omega]
    convert dvd_add d e using 1
    rw [S_step,T_step,pow_succ (2:ℤ[X]) k,mul_pow,pow_succ' 2 t,pow_mul (T k)]
    ring

theorem integral_average (k : ℕ) : (2:ℤ[X])^k ∣ S k 0 := by
  have g : (2:ℤ[X])^k ∣ S k 0 - 2^k * T k ^(2^0) := precision k 0
  exact (dvd_sub_left (dvd_mul_right _ _)).mp g

def numerator (k : ℕ) : ℤ[X] := Classical.choose (integral_average k)

theorem numerator_spec (k : ℕ) : S k 0 = (2:ℤ[X])^k * numerator k :=
  Classical.choose_spec (integral_average k)

theorem average_eval (k : ℕ) (q : ℂ) :
    ∑ a ∈ range (2^k), aeval q (Q k a) = ((2^k:ℕ):ℂ) * aeval q (numerator k) := by
  have u := congrArg (aeval q) (numerator_spec k)
  simpa [S,map_sum,map_ofNat] using u

theorem evaluates (k : ℕ) (q : ℂ) (b : ‖q‖ < 1) :
    ∃ L, HasSum (series (2^k) q) L ∧ aeval q (D k) * L = aeval q (numerator k) := by
  have h : 0 < 2^k := by positivity
  have e := Complex.isPrimitiveRoot_exp (2^k) h.ne'
  refine ⟨_,molien h e b,?_⟩
  rw [← mul_div_assoc,mul_sum]
  have g : (↑(2^k:ℕ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  apply (div_eq_iff g).mpr
  rw [mul_comm (aeval q (numerator k)),← average_eval]
  apply sum_congr rfl
  intro a _
  rw [← clearFactor e q a,mul_assoc,mul_inv_cancel₀ (nz_bin h e b a),mul_one]
end Leaf
