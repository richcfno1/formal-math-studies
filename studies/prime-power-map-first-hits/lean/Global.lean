import Sieve
import Mathlib.Data.Nat.Choose.Factorization

open Finset
open scoped Classical
namespace PrimeMap

variable {m n r : ℕ}

theorem A_contains (n : ℕ) : n.primeCounting ≤ A n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  unfold A count
  apply card_le_card
  intro i hi
  obtain ⟨b,p⟩ := Nat.mem_primesLE.mp hi
  rw [mem_filter]
  exact ⟨mem_Ico.mpr ⟨p.pos,Nat.lt_succ_of_le b⟩,Or.inr p.isPrimePow⟩

theorem central_lower (hm : 4 ≤ m) : 2^m ≤ m.centralBinom := by
  have h := Nat.four_pow_lt_mul_centralBinom m hm
  rw [show 4 = (2:ℕ)*2 by rfl,mul_pow] at h
  have v : 2^m*2^m < 2^m*m.centralBinom :=
    h.trans_le (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  exact (Nat.lt_of_mul_lt_mul_left v).le

theorem central_upper (hm : 0 < m) : m.centralBinom ≤ (2*m)^(2*m).primeCounting := by
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have e : ∏ p ∈ (2*m).primesLE, f p = ∏ p ∈ range (2*m+1), f p := by
    rw [Nat.primesLE_eq_filter_range]
    apply prod_filter_of_ne
    intro p _ h
    contrapose h
    unfold f
    rw [Nat.factorization_eq_zero_of_not_prime _ h,pow_zero]
  calc
    _ = ∏ p ∈ (2*m).primesLE, f p := by rw [e]; exact m.prod_pow_factorization_centralBinom.symm
    _ ≤ ∏ _ ∈ (2*m).primesLE, 2*m :=
      prod_le_prod fun _ _ => Nat.pow_factorization_choose_le (by omega)
    _ = _ := by simp

theorem A_global (hn : 8 ≤ n) (bound : n ≤ 2^r) : n ≤ 3*r*A n := by
  let m := n/2
  have u : 4 ≤ m := by unfold m; omega
  have v : 2*m ≤ n := by unfold m; omega
  have t := calc
    2^m ≤ m.centralBinom := central_lower u
    _ ≤ (2*m)^(2*m).primeCounting := central_upper (by omega)
    _ ≤ (2^r)^(2*m).primeCounting := Nat.pow_le_pow_left (v.trans bound) _
    _ ≤ (2^r)^(A n) := Nat.pow_le_pow_right (by positivity) ((A_contains _).trans (A_mono v))
    _ = 2^(r*A n) := (pow_mul _ _ _).symm
  have c := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp t
  rw [mul_assoc]
  unfold m at c
  omega

end PrimeMap
