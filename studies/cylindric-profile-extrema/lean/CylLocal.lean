import CylThreshold

/-!
# The two coefficients at the first changed residue

Write the difference of potentials as D. If D vanishes up to degree n-1,
the coefficient difference at n is D(n+1)+(m₁−2)D(n), for n at least
three. There is a quadratic correction at n=2.
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section
variable {k h n d : ℕ} {P : Series} (A B : Profile k h)

def delta (t : ℕ) : ℤ :=
  (pot (k+h) (spectrum A) t : ℤ) - pot (k+h) (spectrum B) t

theorem delta_nonneg (hab : Above (k+h) (spectrum A) (spectrum B)) (t : ℕ) :
    0 ≤ delta A B t := sub_nonneg.mpr (Int.ofNat_le.mpr (hab.1 t))

theorem delta_symm (ht : n ≤ k+h) : delta A B (k+h-n) = delta A B n := by
  have := mirror_pot A B ht
  unfold delta
  omega

theorem delta_low (hk : 0 < k) (hn : n ≤ 1) : delta A B n = 0 := by
  have hp (P : Profile k h) : pot (k+h) (spectrum P) n = 0 := by
    have he0 := curvature (spectrum P) (Nat.zero_le (k+h))
    simp only [pot_zero, Nat.reduceSub, zero_add, mul_zero, spectrum_zero P hk] at he0
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact pot_zero _ _
    omega
  simp [delta, hp]

theorem delta_curvature (hd : d ≤ k+h) :
    (spectrum A d : ℤ) - spectrum B d =
      delta A B (d+1) + delta A B (d-1) - 2 * delta A B d := by
  have ha := curvature (spectrum A) hd
  have hb := curvature (spectrum B) hd
  unfold delta
  omega

theorem coeff_next (hd : 1 < d) (m : ℕ) :
    coeff (d+1) (P * part d ^ m) = coeff (d+1) P + m * coeff 1 P := by
  have add (Q : Series) : coeff (d+1) (Q * part d) = coeff (d+1) Q + coeff 1 Q := by
    have he : Q * part d - X^d * (Q * part d) = Q := by
      rw [show Q * part d - X^d * (Q * part d) = Q * ((1-X^d) * part d) by ring,
        part_inverse (by omega), mul_one]
    have ha := congrArg (coeff (d+1)) he
    rw [map_sub, coeff_X_pow_mul', ite_eq_left (by omega),
      Nat.add_sub_cancel_left] at ha
    have ht := agree_mul (P := Q) (Q := Q) (fun _ _ => rfl) (agree_one hd) 1 le_rfl
    rw [mul_one] at ht
    rw [ht] at ha
    omega
  induction m with
  | zero => simp
  | succ m ih =>
    have ht := agree_mul (P := P) (Q := P) (fun _ _ => rfl) (agree_pow (agree_one hd) m) 1 le_rfl
    rw [one_pow, mul_one] at ht
    rw [pow_succ, ← mul_assoc, add, ht, ih, Nat.cast_succ]
    ring

theorem coeff_prefix (hk : 0 < k) (hd : 1 < d) :
    coeff 1 (prefixProd (spectrum A) d) = (spectrum A 1 : ℤ) := by
  have he := finite_reduce (N := d-1) (spectrum A) (show 1 ≤ d-1 by omega)
  have ha : euler (d-1) 0 (spectrum A) = prefixProd (spectrum A) d := by
    simp [euler,row,tail,prefixProd,Nat.sub_add_cancel (show 1 ≤ d by omega)]
  unfold prefixProd at he
  rw [ha, prod_range_succ, coeff_many (by simp [constant_part]) (by decide)] at he
  simpa [spectrum_zero A hk, coeff_one] using he

theorem coeff_second (hk : 0 < k) (hd : 1 < d) (hle : d+1 ≤ k+h) :
    count A (d+1) = coeff (d+1) (prefixProd (spectrum A) d) +
      spectrum A d * (spectrum A 1 : ℤ) + spectrum A (d+1) := by
  rw [triangular A hk (by omega) hle, prefixProd, prod_range_succ, coeff_next hd]
  rw [show (∏ j ∈ range d, part j ^ spectrum A j) = prefixProd (spectrum A) d from rfl,
    coeff_prefix A hk hd]

theorem delta_local (hk : 0 < k) (hd : 1 < d) (hle : d+1 ≤ k+h)
    (hz : ∀ j ≤ d, delta A B j = 0) :
    count A (d+1) - count B (d+1) =
      delta A B (d+1+1) + ((spectrum A 1 : ℤ)-2) * delta A B (d+1) := by
  have he (j : ℕ) (hj : j < d) : spectrum A j = spectrum B j := by
    have ht := delta_curvature A B (show j ≤ k+h by omega)
    rw [hz (j+1) hj, hz _ (by omega), hz _ (by omega)] at ht
    omega
  have hp : prefixProd (spectrum A) d = prefixProd (spectrum B) d := by
    refine prod_congr rfl fun j hj => ?_
    rw [he j (mem_range.mp hj)]
  have h1 := delta_curvature A B (show d ≤ k+h by omega)
  have h2 := delta_curvature A B hle
  rw [Nat.add_sub_cancel, hz d le_rfl] at h2
  rw [hz d le_rfl, hz (d-1) (by omega)] at h1
  rw [coeff_second A hk hd hle, coeff_second B hk hd hle, hp, ← he 1 hd]
  have h3 : (spectrum A d : ℤ) = spectrum B d + delta A B (d+1) := by omega
  rw [h3, show (spectrum A (d+1) : ℤ) =
    delta A B (d+1+1) - 2*delta A B (d+1) + spectrum B (d+1) by omega]
  ring

theorem coeff_two (m : ℕ) :
    2 * coeff 2 (part 1 ^ m) = (m : ℤ) * (m+1) := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    have he : part 1 ^ (m+1) - X^1 * part 1 ^ (m+1) = part 1 ^ m := by
      rw [pow_succ, show part 1 ^ m * part 1 - X^1 * (part 1 ^ m * part 1) =
        part 1 ^ m * ((1-X^1) * part 1) by ring, part_inverse (by decide), mul_one]
    have ha := congrArg (coeff 2) he
    have h1 := coeff_many (P := 1) (by simp) (d := 1) (by decide) (m+1)
    simp [coeff_one] at h1
    rw [map_sub, coeff_X_pow_mul', ite_eq_left (by decide), show 2-1=1 by decide, h1] at ha
    rw [Nat.cast_succ, show coeff 2 (part 1 ^ (m+1)) = coeff 2 (part 1 ^ m) + (m+1) by omega,
      mul_add, ih]
    ring

theorem degree_two (hk : 0 < k) (hh : 0 < h) :
    2 * count A 2 = (spectrum A 1 : ℤ) * (spectrum A 1 + 1) + 2 * spectrum A 2 := by
  have he : prefixProd (spectrum A) 2 = part 1 ^ spectrum A 1 := by
    simp [prefixProd, prod_range_succ, spectrum_zero A hk]
  rw [triangular A hk (by decide) (by omega), he, mul_add, coeff_two]

theorem delta_two (hk : 0 < k) (hh : 0 < h) :
    delta A B 2 = (spectrum A 1 : ℤ) - spectrum B 1 := by
  have he := delta_curvature A B (show 1 ≤ k+h by omega)
  rw [show 1+1=2 by decide, delta_low A B hk (show 1-1 ≤ 1 by decide), delta_low A B hk le_rfl] at he
  omega

theorem delta_quadratic (hk : 0 < k) (hh : 0 < h) :
    2 * (count A 2 - count B 2) =
      2 * delta A B 3 + ((spectrum A 1 : ℤ) + spectrum B 1 - 3) * delta A B 2 := by
  have he := delta_curvature A B (show 2 ≤ k+h by omega)
  rw [show 2+1=3 by decide, delta_low A B hk (show 2-1 ≤ 1 by decide), delta_two A B hk hh] at he
  rw [mul_sub, degree_two A hk hh, degree_two B hk hh, delta_two A B hk hh,
    show (spectrum A 2 : ℤ) = spectrum B 2 + delta A B 3 -
      2*((spectrum A 1 : ℤ) - spectrum B 1) by omega]
  ring

end
end Cylinder
