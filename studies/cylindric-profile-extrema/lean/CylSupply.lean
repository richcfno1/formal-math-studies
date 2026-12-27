import CylPeriod

/-!
# Strict coefficients from residual part colors

A comparison starts by changing the two ends of a positive interval.
Unused parts of sizes 1, 2, or 3, together with the positive summand
from that first change, suffice to fill all offsets of size at least two.
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section
variable {N a b n : ℕ} {P Q R : Series}

theorem grant_repackage {d : ℕ} (hg : Grant a b P) (hq : Cone Q) (hr : Good R)
    (he : part b * part (b+1) * Q = part d * part (d+1) * R) :
    Grant a d (P*Q) := by
  have h := cone_mul hg hq
  have h' := grant_mul (a := a) (b := d) (P := X^a * (part d * part (d+1)))
    (by unfold Grant; rw [sub_self]; exact cone_zero) hr
  unfold Grant at *
  rw [mul_assoc (X^a) _ R, ← he, ← mul_assoc] at h'
  convert cone_add h h' using 1
  ring

def step (N L : ℕ) (r : ℕ → ℕ) (a b : ℕ) : Series :=
  euler N L (pair r a (b+1)) - euler N L (pair r (a+1) b)

theorem step_add (L : ℕ) (r : ℕ → ℕ) {d : ℕ} (hd : d ≤ N) (hab : a < b) (hb : b < N) :
    step N L (add r d) a b = step N L r a b * row N L d := by
  have he (w : ℕ → ℕ) : step N L w a b =
      euler N L w * (row N L a * row N L (b+1) - row N L (a+1) * row N L b) := by
    rw [step, euler_pair _ _ (by omega) (by omega), euler_pair _ _ (by omega) (by omega),
      mul_sub]
  rw [he, he, euler_add L r hd, mul_right_comm]

theorem spare_one (L : ℕ) (r : ℕ → ℕ) (hr : 3 ≤ r 1) (ha : 0 < a) (hab : a < b)
    (hb : b < N) (hn : a ≤ n) : 0 < coeff n (step N L r a b) := by
  obtain ⟨v,rfl⟩ := peel (show 0 < r 1 by omega)
  have hv : 2 ≤ v 1 := by simp [add] at hr; omega
  have hg := euler_shift L v hv ha hab hb
  have hl := cone_mul hg (good_part 1).1
  have hx := cone_mul (cone_mul (cone_X a) (good_part 1).1)
    (good_mul (good_part a) (good_part (a+1))).2
  have ht : Cone (step N L v a b * part 1 - X^a * part 1) := by
    convert cone_add hl hx using 1
    unfold step
    ring
  have hp : Cone (step N L v a b * part 1 * tail N L 1 - X^a * part 1) := by
    convert cone_add ht (cone_mul (cone_mul (grant_cone hg) (good_part 1).1)
      (tail_good N L 1).2) using 1
    unfold step
    ring
  rw [step_add L v (by omega) hab hb, row, ← mul_assoc]
  have := hp n
  rw [map_sub, sub_nonneg, coeff_X_pow_mul', ite_eq_left hn] at this
  exact lt_of_lt_of_le (by simp [part]) this

theorem spare_pair (L : ℕ) (r : ℕ → ℕ) (hr : 2 ≤ r 1) (ha : 3 ≤ a) (hab : a < b)
    (hb : b < N) (h2 : 0 < r 2) (h3 : a = 3 ∨ 0 < r 3) :
    Grant a 2 (step N L r a b) := by
  obtain ⟨v,rfl⟩ := peel h2
  have hv : 2 ≤ v 1 := by simpa [add] using hr
  rw [step_add L v (by omega) hab hb, row, ← mul_assoc]
  apply grant_mul _ (tail_good _ _ _)
  rcases h3 with rfl | h3
  · exact grant_repackage (euler_shift L v hv (by omega) hab hb) (good_part 2).1
      (good_part 4) (by ring)
  have h3' : 0 < v 3 := by simpa [add] using h3
  obtain ⟨z,rfl⟩ := peel h3'
  have hz : 2 ≤ z 1 := by simpa [add] using hv
  rw [step_add L z (by omega) hab hb, row, ← mul_assoc, mul_right_comm, mul_assoc _ (part 3)]
  exact grant_mul (grant_repackage (euler_shift L z hz (by omega) hab hb)
      (good_mul (good_part 3) (good_part 2)).1
      (good_mul (good_part a) (good_part (a+1))) (by ring)) (tail_good _ _ _)

end
end Cylinder
