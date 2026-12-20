import ConeSum

noncomputable section
namespace Leaf
open Polynomial Finset

variable {k : ℕ} {z : ℂ}
theorem even_root (e : IsPrimitiveRoot z (2^(k+1))) :
    IsPrimitiveRoot (z^2) (2^k) := e.pow (by positivity) (by ring)

theorem half_turn (e : IsPrimitiveRoot z (2^(k+1))) : z^(2^k) = -1 := by
  have u : z^(2^k) ≠ 1 := by
    rw [Ne,e.pow_eq_one_iff_dvd]
    intro d
    have t := Nat.le_of_dvd (show 0 < 2^k by positivity) d
    exact (Nat.pow_lt_pow_right (show 1 < 2 by decide) (Nat.lt_succ_self _)).not_ge t
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (sub_ne_zero.mpr u)
  rw [mul_zero,sub_neg_eq_add,mul_comm,← sq_sub_sq,one_pow,← pow_mul,← pow_succ,
    e.pow_eq_one,sub_self]

theorem sum_double {M : Type} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2^(k+1)), f i =
      (∑ i ∈ range (2^k),f (2*i)) + ∑ i ∈ range (2^k),f (2*i+1) := by
  rw [pow_succ]
  generalize 2^k = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*2 = n*2+1+1 by omega, sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun i => f (2*i)),sum_range_succ (fun i => f (2*i+1)),mul_comm n]
    ac_rfl

theorem even_bin (e : IsPrimitiveRoot z (2^(k+1))) (q : ℂ) (j : ℕ) :
    bin (2^(k+1)) z q (2*j) = (bin (2^k) (z^2) q j)^2 := by
  have u : ((z^2)^j)^(2^k) = 1 := by
    rw [← pow_mul,mul_comm j,pow_mul,(even_root e).pow_eq_one,one_pow]
  simp only [bin,show (2:ℕ)^(k+1)=2^k+2^k by ring,prod_range_add,pow_mul z 2 j,
    pow_add ((z^2)^j),u,one_mul]
  exact (sq _).symm

theorem odd_bin (e : IsPrimitiveRoot z (2^k)) (q : ℂ) (j : ℕ) :
    bin (2^k) z q (2*j+1) = 1 - q^(2^k) := by
  induction k generalizing z q with
  | zero => simp [bin]
  | succ k ih =>
    have u : (z^(2*j+1))^(2^k) = -1 := by
      rw [← pow_mul,mul_comm (2*j+1),pow_mul,half_turn e,
        (show Odd (2*j+1) from ⟨j,rfl⟩).neg_pow,one_pow]
    have g := ih (even_root e) (q^2)
    rw [show q^(2^(k+1)) = (q^2)^(2^k) by rw [← pow_mul,pow_succ'],← g]
    rw [bin,bin,show (2:ℕ)^(k+1)=2^k+2^k by ring,prod_range_add,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [pow_add _ (2^k),u,
      show (z^2)^(2*j+1) = (z^(2*j+1))^2 by rw [← pow_mul,mul_comm 2, pow_mul],
      show ((z^(2*j+1))^2)^i = ((z^(2*j+1))^i)^2 by rw [← pow_mul (z^(2*j+1)),mul_comm 2 i,pow_mul]]
    ring
end Leaf
