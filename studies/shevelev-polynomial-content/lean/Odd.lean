import Two
import Mathlib.Algebra.Field.ZMod

namespace Shevelev
noncomputable section
open Polynomial

theorem base_odd {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    ¬p ∣ mass (F p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hd⟩ := hp.odd_of_ne_two (by omega)
  let z : ZMod p := -2*(d:ZMod p)
  have h : 2*(d:ZMod p)+1=0 := by
    simpa [hd] using (ZMod.natCast_eq_zero_iff (2*d+1) p).mpr (dvd_of_eq hd)
  have nz (k : ℕ) (hk : k ≤ d) : D (z+d) k ≠ 0 := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      rw [D]
      refine mul_ne_zero (ih (by omega)) ?_
      have u : ¬p ∣ d+k+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [← ZMod.natCast_eq_zero_iff] at u
      push_cast at u
      unfold z
      intro hz
      exact u (by linear_combination -hz)
  intro e
  have t := congrArg (evalRingHom (z+d)) ((test p p).mp e)
  rw [map_S,map_zero,show evalRingHom (z+d) X=z+d by simp] at t
  rw [show S (z+d) (z+d) p=S (z+d) (z+d) (2*d+1) by rw [← hd],
      fold_odd z d h,O,show z+2*(d:ZMod p)=0 by unfold z; ring,
      mul_zero,zero_mul,zero_add] at t
  exact mul_ne_zero (nz d le_rfl) (nz d le_rfl) t

theorem nine : ¬9 ∣ mass (F 9) := by
  intro h
  have e := (mass_iff _ _).mp h 7
  have val : F 9 =
      9*X^8+84*X^7+2058*X^6+6096*X^5+53121*X^4+
      48876*X^3+186732*X^2+25584*X+40320 := by
    norm_num [F,S,D]
    ring
  rw [val] at e
  norm_num [coeff_add,coeff_ofNat_mul,coeff_X_pow,coeff_X] at e

theorem lower_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p^e ∣ mass (F (p^(e+1))) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ' p (e+1)]
    have z := (pc _ _).mpr (dvd_refl (p^(e+1)))
    refine (expand_test _ _ p (by rw [z,zero_mul]) ?_).mpr ?_
    · intro w g _ hw hg
      rw [z,zero_dvd_iff] at hw hg
      simp [hw,hg]
    · rw [pow_succ',cancel_mass p _ _ hp.pos]
      rwa [← pow_succ']

theorem upper_pow {p : ℕ} (hp : p.Prime) (ho : 2 < p) (e : ℕ) :
    ¬p^(e+1) ∣ mass (F (p^(e+1))) := by
  induction e with
  | zero => simpa using base_odd hp ho
  | succ e ih =>
    have hn : p ∣ p^(e+1) := dvd_pow_self _ (by omega)
    by_cases h : p=3 ∧ e=0
    · obtain ⟨rfl,rfl⟩ := h
      exact nine
    have l : 3<p ∨ p ∣ mass (F (p^(e+1))) := by
      by_cases t : 3<p
      · exact .inl t
      exact .inr ((dvd_pow_self p (by omega : e ≠ 0)).trans (lower_pow hp e))
    rw [pow_succ' p (e+1),lift_odd hp ho hn l]
    exact ih

end
end Shevelev
