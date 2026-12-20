import Hankel

open Real MeasureTheory
noncomputable section
namespace Zhao

theorem ready_step {n k : ℕ} (hn : 28 ≤ n) (h : ready n k) : ready (n+1) k := by
  unfold ready degree at *
  set u := 4*(n+k)+1+2
  have hu : 20 ≤ u := by unfold u;omega
  have h₁ : (u+4)^3 ≤ 2*u^3 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hu
    rw [hm]
    nlinarith [Nat.zero_le (m^3)]
  rw [show 4*(n+1+k)+1+2 = u+4 by unfold u;omega,pow_succ 2 n]
  omega

theorem threshold {n k j : ℕ} (hk : k ≤ 4*2^j) (hn : 28+3*j ≤ n) : ready n k := by
  induction n,hn using Nat.le_induction with
  | succ n hn ih => exact ready_step (by omega) ih
  | base =>
    have hs : 4*(28+3*j+k)+1+2 ≤ 131*2^j := by
      have he : j < 2^j := Nat.lt_pow_self (by omega)
      omega
    unfold ready degree
    calc
      _ ≤ 96*(131*2^j)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = 96*131^3*2^(3*j) := by rw [mul_pow,← pow_mul, mul_comm j 3];ring
      _ < 2^28*2^(3*j) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := (pow_add _ _ _).symm

theorem all_orders {A : ℕ → ℝ} (h : Source A) {k j : ℕ} (hk : k ≤ 4*2^j) :
    StrictFrom (delta A k) (29+3*j) := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  exact uniform h (threshold hk (by omega))

theorem eventual {A : ℕ → ℝ} (h : Source A) (k : ℕ) :
    ∃ N ≥ 1, StrictFrom (delta A k) N := by
  have hh : k < 2^k := Nat.lt_pow_self (by omega)
  exact ⟨29+3*k,by omega,all_orders h (by omega)⟩

end Zhao
