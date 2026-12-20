import Sieve

noncomputable section
namespace Cera
open Finset Filter Topology

variable {P Q : ℤ} {U : Sequence} {p r : ℕ}

theorem Lucas.addition (h : Lucas P Q U) (r n : ℕ) :
    U (r+n) = U (r+1)*U n + U r*U (n+1) - P*U r*U n ∧
    U (r+n+1) = U (r+1)*U (n+1) - Q*U r*U n := by
  induction n with
  | zero => simp [h.zero,h.one]
  | succ n ih =>
    rw [← add_assoc r n 1,h.step (r+n),h.step n,ih.1,ih.2]
    constructor <;> ring

theorem Lucas.lift_pair (h : Lucas P Q U) {z : ℤ} (hd : z ∣ U r * U r) (k : ℕ) :
    U (r*(k+1)) ≡ (k+1)*U (r+1)^k*U r [ZMOD z] ∧
    U (r*(k+1)+1) ≡ U (r+1)^(k+1) [ZMOD z] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (c : ℤ) : (c*U r*U (r*(k+1))) ≡ 0 [ZMOD z] := by
      apply (ih.1.mul_left (c*U r)).trans
      rw [Int.modEq_zero_iff_dvd]
      convert dvd_mul_of_dvd_right hd (c*(k+1)*U (r+1)^k) using 1
      ring
    rw [Nat.mul_succ r (k+1),add_comm (r*(k+1)) r,
      (h.addition r _).1,(h.addition r _).2]
    constructor
    · apply (((ih.1.mul_left (U (r+1))).add (ih.2.mul_left (U r))).sub (he P)).trans
      rw [Int.modEq_iff_dvd]
      push_cast
      ring_nf
      exact dvd_zero _
    · apply ((ih.2.mul_left (U (r+1))).sub (he Q)).trans
      rw [Int.modEq_iff_dvd]
      ring_nf
      exact dvd_zero _

theorem Lucas.lift (h : Lucas P Q U) (hp : p.Prime) (j : ℕ)
    (hr : p^(j+1) ∣ (U r).natAbs) : p^(j+2) ∣ (U (r*p)).natAbs := by
  rw [← Int.natCast_dvd,Nat.cast_pow] at hr ⊢
  have hd : (p:ℤ)^(j+2) ∣ U r * U r := by
    refine dvd_trans ?_ (mul_dvd_mul hr hr)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have hx := (h.lift_pair hd (p-1)).1
  have h₁ : 1 ≤ p := hp.pos
  rw [Nat.sub_add_cancel h₁,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h₁] at hx
  rw [hx.dvd_iff,show (p:ℤ)^(j+2) = (p:ℤ)*(p:ℤ)^(j+1) by ring]
  exact mul_dvd_mul (dvd_mul_right _ _) hr

theorem Lucas.jump (h : Lucas P Q U) (hp : p.Prime) (hr : Ranked U p) (j : ℕ) :
    hr.d (j+1) ≤ p*hr.d j := by
  rw [mul_comm]
  apply Nat.le_of_dvd (mul_pos (hr.pos _) hp.pos)
  rw [← hr.test]
  exact h.lift hp j ((hr.test _ _).mpr (dvd_refl _))

end Cera
