import Squares

noncomputable section
namespace ExtendedBell
open Finset


def pair (a b : ℕ) : Params := a ::ₘ b ::ₘ 0

variable {a b : ℕ}

theorem arithmetic (p : 1 ≤ a) (h : a ≤ b) (t : a*b ∣ (a+1)*(b+1)) :
    a=1 ∧ (b=1 ∨ b=2) ∨ a=2 ∧ b=3 := by
  have u : a*b ∣ a+b+1 := by
    rw [Nat.dvd_add_iff_right (dvd_refl (a*b)),show a*b+(a+b+1)=(a+1)*(b+1) by ring]
    exact t
  have v := Nat.le_of_dvd (by omega : 0 < a+b+1) u
  have w : a ≤ 2 := by
    by_contra! e
    nlinarith
  rcases (show a=1 ∨ a=2 by omega) with rfl|rfl
  · left
    rw [one_mul,show 1+b+1=b+2 by omega] at u
    exact ⟨rfl,(Nat.dvd_prime Nat.prime_two).mp
      ((Nat.dvd_add_iff_right (dvd_refl b)).mpr u)⟩
  right
  have k : b=2 ∨ b=3 := by omega
  rcases k with rfl|rfl
  · exact absurd u (by decide)
  exact ⟨rfl,rfl⟩

theorem exceptional : B (pair 1 2) 3 = 53/3 := by
  rw [third,second]
  unfold pair ker
  simp only [Q_cons,Q_empty]
  norm_num [Nat.ascFactorial_succ]

theorem nonintegral : ¬IntegerAt (B (pair 1 2) 3) := by
  rw [exceptional]
  rintro ⟨m,h⟩
  have t : 53 = m * 3 := by exact_mod_cast (div_eq_iff (by norm_num : (3:ℚ) ≠ 0)).mp h
  omega

theorem sorted_iff (u : a ≤ b) : Whole (B (pair a b)) ↔ a=0 ∧ b≤1 := by
  constructor
  · intro h
    have t := necessary h
    rw [pair,one_cons,one_cons,Q_empty,mul_one,rise_cons,rise_cons,show rise 0=1 by simp [rise],
      mul_one] at t
    rcases arithmetic (a := a+1) (b := b+1) (by omega) (by omega) t with v|v
    · omega
    have x : a=1 := by omega
    have y : b=2 := by omega
    rw [x,y] at h
    exact absurd (h 3) nonintegral
  rintro ⟨rfl,t⟩
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact integral (repeated_one 2)
  rw [pair,Multiset.cons_swap]
  simpa [Multiset.range_succ] using block 2

theorem pair_iff (a b : ℕ) : Whole (B (pair a b)) ↔ (a=0 ∧ b≤1) ∨ (b=0 ∧ a≤1) := by
  rcases le_total a b with h|h
  · rw [sorted_iff h]; omega
  rw [show pair a b=pair b a by unfold pair; rw [Multiset.cons_swap],sorted_iff h]
  omega

end ExtendedBell
