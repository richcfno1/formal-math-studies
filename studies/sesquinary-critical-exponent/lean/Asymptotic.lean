import Spectrum

namespace SQ

theorem remove_three (p : ℕ) (hp : 0 < p) :
    ∃ k q : ℕ, p = 3^k*q ∧ q%3 ≠ 0 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases c : p%3=0
    · obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero c
      obtain ⟨k,q,e,g⟩ := ih r (by omega) (by omega)
      exact ⟨k+1,q,by rw [e,pow_succ]; ring,g⟩
    · exact ⟨0,p,by simp,c⟩

theorem scale {i m k q : ℕ} (hq : q%3≠0) (a : Agree t i (3^k*q) m) :
    2^k*(m+1) ≤ 10*3^k := by
  induction k generalizing i m q with
  | zero =>
    simp only [pow_zero,one_mul] at a ⊢
    have u := t_short a hq
    omega
  | succ k ih =>
    rw [pow_succ,show 3^k*3*q=3*(3^k*q) by ring] at a
    have g := t_down a
    rw [show 2*(3^k*q)=3^k*(2*q) by ring] at g
    have t := ih (by omega : 2*q%3≠0) g
    rw [pow_succ,pow_succ]
    have u : 2*(m+1) ≤ 3*((2*m+1)/3+1) := by omega
    nlinarith [Nat.mul_le_mul_left (2^k) u]

theorem scaled_square {i m k q : ℕ} (hq : q%3≠0) (a : Agree t i (3^k*q) m) :
    (m+1)^2 ≤ 100*3^k := by
  have c := Nat.pow_le_pow_left (scale hq a) 2
  have u : (3^k:ℕ) ≤ (2^k)^2 := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (3:ℕ)^k by positivity)
  calc
    _ ≤ (2^k)^2*(m+1)^2 := Nat.mul_le_mul_right _ u
    _ = (2^k*(m+1))^2 := by ring
    _ ≤ (10*3^k)^2 := c
    _ = _ := by ring

theorem t_radius {i m p : ℕ} (hp : 0 < p) (a : Agree t i p m) : m^2 ≤ 100*p := by
  obtain ⟨k,q,rfl,g⟩ := remove_three p hp
  have u := scaled_square g a
  have hq : 1 ≤ q := by omega
  have v : 3^k ≤ 3^k*q := by simpa using Nat.mul_le_mul_left (3^k) hq
  exact le_trans (Nat.pow_le_pow_left (show m ≤ m+1 by omega) 2)
    (le_trans u (Nat.mul_le_mul_left 100 v))

theorem x_radius {i m p : ℕ} (hp : 0 < p) (a : Agree X i p m) : m^2 ≤ 300*p := by
  by_cases d : p%3=0
  · obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero d
    have u := t_radius (by omega) (x_down a)
    have v : m ≤ 3*((m+2)/3) := by omega
    nlinarith [Nat.pow_le_pow_left v 2]
  · have e := x_short a d
    nlinarith

theorem arbitrarily_small_excess (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ i m, Agree X i p m →
      ((m:ℝ)+p)/(p:ℝ) < 1+ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (300/ε^2)
  refine ⟨k+1,fun p hp i m a => ?_⟩
  have cp : 0 < p := by omega
  have tp : (0:ℝ) < p := by exact_mod_cast cp
  have g : (m:ℝ)^2 ≤ 300*p := by exact_mod_cast x_radius cp a
  have j : 300 < (p:ℝ)*ε^2 := (div_lt_iff₀ (by positivity)).mp
    (lt_trans hk (by exact_mod_cast (show k < p by omega)))
  have u : (m:ℝ)^2 < (p*ε)^2 := by
    nlinarith [mul_lt_mul_of_pos_left j tp]
  rw [div_lt_iff₀ tp]
  nlinarith [mul_pos tp he]

end SQ
