import Fibres

noncomputable section
open Finset
namespace PrimeMap

def exponent (w : ℕ) := w.factorization w.minFac
def T (n : ℕ) := S n + exponent (W n)

variable {p r i n : ℕ}

theorem exponent_pow (hp : p.Prime) (h : 0 < r) : exponent (p^r) = r := by
  rw [exponent,hp.pow_minFac h.ne',Nat.factorization_pow]
  simp [hp.factorization_self]

theorem power_steps (hp : p.Prime) (h : i ≤ r) : P^[i] (p^r) = p^(r-i) := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Function.iterate_succ_apply,P_power hp (by omega),pow_succ',Nat.mul_div_cancel_left _ hp.pos,
        ih (by omega),Nat.succ_sub_succ_eq_sub]

theorem landmark_time (h : landmark n) : P^[exponent n] n = 1 := by
  rcases h with rfl|v
  · exact Function.iterate_fixed P_one _
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp v
  rw [exponent_pow hq hk,power_steps hq le_rfl,Nat.sub_self,pow_zero]

theorem landmark_min (h : landmark n) (e : P^[i] n = 1) : exponent n ≤ i := by
  rcases h with rfl|v
  · simp [exponent]
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp v
  rw [exponent_pow hq hk]
  by_contra! t
  rw [power_steps hq t.le] at e
  exact (hq.isPrimePow.pow (by omega : k-i ≠ 0)).ne_one e

theorem T_reaches (hn : 0 < n) : P^[T n-1] n = 1 := by
  have := S_pos hn
  rw [show T n-1=exponent (W n)+(S n-1) by unfold T; omega,
    Function.iterate_add_apply,← W]
  exact landmark_time (W_landmark hn)

theorem T_min (hn : 0 < n) (h : P^[i] n = 1) : T n ≤ i+1 := by
  have := earliest hn (Or.inl h)
  have hp := S_pos hn
  rw [show i=i-(S n-1)+(S n-1) by omega,Function.iterate_add_apply,← W] at h
  have u := landmark_min (W_landmark hn) h
  unfold T
  omega

theorem time_power (hp : p.Prime) (h : W n = p^r) : T n-S n = r := by
  rw [T,Nat.add_sub_cancel_left,h]
  cases r with
  | zero => simp [exponent]
  | succ k => exact exponent_pow hp (Nat.succ_pos k)

theorem time_fibres (r n : ℕ) (h : 2^r ≤ n) :
    n ≤ R (2^r) * count (fun i => T i-S i = r) n := by
  have hw : landmark (2^r) := by
    cases r with
    | zero => exact .inl rfl
    | succ j => exact .inr (Nat.prime_two.isPrimePow.pow (by omega))
  apply le_trans (fibre_bound hw h)
  apply Nat.mul_le_mul_left
  unfold G H
  rw [count_sum,count_sum]
  apply sum_le_sum
  intro i _
  split
  next e =>
    rw [ite_eq_left (time_power Nat.prime_two e)]
  exact Nat.zero_le _

theorem mean_bound (hn : 2 ≤ n) :
    n ≤ 2 * ∑ i ∈ Ico 1 (n+1), (T i - S i) := by
  apply le_trans (half hn)
  apply Nat.mul_le_mul_left
  unfold F H
  rw [count_sum]
  apply sum_le_sum
  intro i hi
  split
  next e =>
    have t := (W_landmark (show 0 < i from (mem_Ico.mp hi).1)).resolve_left (by omega)
    obtain ⟨q,k,hq,hk,hpow⟩ := (isPrimePow_nat_iff _).mp t
    rw [time_power hq hpow.symm]
    exact hk
  exact Nat.zero_le _

end PrimeMap
