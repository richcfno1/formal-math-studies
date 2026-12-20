import Doubling

noncomputable section
namespace Kaprekar
open Finset


def sign (r j : ℕ) := (2:ZMod r)^j=1 ∨ (2:ZMod r)^j= -1

variable {r m n : ℕ} {u : Triple}

theorem finite_power (h : r%2=1) : ∃ j, 0<j ∧ sign r j := by
  have : NeZero r := ⟨by omega⟩
  have p : Nat.Coprime 2 r := Nat.coprime_two_left.mpr ⟨r/2,by omega⟩
  let z := ZMod.unitOfCoprime 2 p
  refine ⟨orderOf z,orderOf_pos z,Or.inl ?_⟩
  have t := congrArg (fun v : (ZMod r)ˣ => (v:ZMod r)) (pow_orderOf_eq_one z)
  simpa only [Units.val_pow_eq_pow_val,Units.val_one,z,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using t

open scoped Classical
def sigma (r : ℕ) := if h : r%2=1 then Nat.find (finite_power h) else 0

theorem sigma_spec (h : r%2=1) : 0<sigma r ∧ sign r (sigma r) := by
  unfold sigma
  rw [dite_eq_left h]
  exact Nat.find_spec (finite_power h)

theorem sigma_le (h : r%2=1) (p : 0<n) (t : sign r n) : sigma r ≤ n := by
  unfold sigma
  rw [dite_eq_left h]
  exact Nat.find_min' (finite_power h) ⟨p,t⟩

theorem sign.diff (h : sign r m) (t : sign r n) (w : m ≤ n) : sign r (n-m) := by
  have v : (2:ZMod r)^n = 2^(n-m)*2^m := by rw [← pow_add,Nat.sub_add_cancel w]
  unfold sign at *
  rw [v] at t
  rcases h with h|h
  · simpa [h] using t
  rw [h,mul_neg_one,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg,neg_neg] at t
  exact t.symm

theorem sigma_dvd (h : r%2=1) (t : sign r n) : sigma r ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases p : n=0
    · rw [p]; exact dvd_zero _
    have s := sigma_spec h
    have q := sigma_le h (by omega) t
    have v := ih (n-sigma r) (by omega) (s.2.diff t q)
    exact (Nat.sub_add_cancel q) ▸ dvd_add v (dvd_refl (sigma r))

theorem signal (h : Good u) (e : sign (mass u) n) : Function.IsPeriodicPt move n u :=
  (exact_test h n).mpr (scale_sign e _).symm

theorem bound (h : Good u) :
    0 < Function.minimalPeriod move u ∧ Function.minimalPeriod move u ∣ sigma (mass u) := by
  obtain ⟨p,t⟩ := sigma_spec h.odd
  have e := signal h t
  exact ⟨e.minimalPeriod_pos p,e.minimalPeriod_dvd⟩

end Kaprekar
