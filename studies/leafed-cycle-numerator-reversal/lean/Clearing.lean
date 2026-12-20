import Dyadic

noncomputable section
namespace Leaf
open Polynomial Finset

def T (k : ℕ) : ℤ[X] :=
  ∏ i ∈ range k, (1-X^(2^(k-(i+1))))^(2^i)

def D (k : ℕ) : ℤ[X] := (1 - X^(2^k)) * T k
def B (k : ℕ) : ℤ[X] := 1 + X^(2^k)

theorem T_zero : T 0 = 1 := by simp [T]
theorem T_step (k : ℕ) : T (k+1) = (1-X^(2^k)) * T k ^ 2 := by
  rw [T,T,prod_range_succ',← prod_pow, mul_comm]
  simp only [Nat.add_sub_add_right,Nat.sub_zero,pow_zero,pow_one]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_succ 2 i, pow_mul]

theorem D_step (k : ℕ) : D (k+1) = B k * D k ^ 2 := by
  rw [D,D,T_step,pow_succ 2 k,pow_mul,B]
  ring

def Q : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | k+1, a => if a % 2 = 0 then B k * Q k (a/2) ^ 2 else T (k+1)

theorem Q_even (k j : ℕ) : Q (k+1) (2*j) = B k * Q k j ^ 2 := by
  rw [Q,ite_eq_left (by omega),show 2*j/2=j by omega]

theorem Q_odd (k j : ℕ) : Q (k+1) (2*j+1) = T (k+1) := by
  rw [Q,ite_eq_right (by omega)]

theorem clearFactor {k : ℕ} {z : ℂ} (e : IsPrimitiveRoot z (2^k)) (q : ℂ) (a : ℕ) :
    (aeval q (Q k a)) * bin (2^k) z q a = aeval q (D k) := by
  induction k generalizing z a with
  | zero =>
    simp [Q,D,T_zero,bin]
  | succ k ih =>
    have u : a = 2*(a/2) ∨ a = 2*(a/2)+1 := by omega
    obtain u|u := u
    · rw [u,Q_even,D_step,even_bin e,map_mul,map_mul,map_pow,map_pow,
        mul_assoc,← mul_pow,ih (even_root e)]
    rw [u,Q_odd,odd_bin e,D,map_mul,map_sub,map_pow,aeval_X,map_one,mul_comm]

def S (k t : ℕ) : ℤ[X] := ∑ a ∈ range (2^k), Q k a ^ (2^t)

theorem S_step (k t : ℕ) :
    S (k+1) t =
      B k ^ (2^t) * S k (t+1) + (2:ℤ[X])^k * T (k+1)^(2^t) := by
  rw [S,S,sum_double]
  simp only [Q_even,Q_odd,mul_pow,← pow_mul,pow_succ' 2 t,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]

theorem congr_power (x y : ℤ[X]) (u : 2 ∣ x - y) (t : ℕ) :
    (2:ℤ[X])^(t+1) ∣ x^(2^t) - y^(2^t) := by
  induction t with
  | zero => simpa using u
  | succ t ih =>
    let a := x^(2^t)
    let b := y^(2^t)
    have c : 2 ∣ a - b := dvd_trans (dvd_pow_self _ (by omega)) ih
    have d : 2 ∣ a+b := by
      rw [show a+b=a-b+2*b by ring]
      exact dvd_add c (dvd_mul_right _ _)
    rw [pow_succ 2 (t+1),pow_succ (2:ℕ) t,pow_mul,pow_mul,sq_sub_sq,mul_comm (_+_ : ℤ[X])]
    exact mul_dvd_mul ih d
end Leaf
