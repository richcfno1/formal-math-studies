import Expansion

namespace Shevelev
noncomputable section
open Polynomial

def mass (f : ℤ[X]) := f.content.natAbs
def F (n : ℕ) : ℤ[X] := S X X n

theorem mass_iff (f : ℤ[X]) (q : ℕ) :
    q ∣ mass f ↔ ∀ i, (q:ℤ) ∣ f.coeff i := by
  unfold mass
  rw [← C_dvd_iff_dvd_coeff,← dvd_content_iff_C_dvd,← Int.natAbs_dvd_natAbs]
  simp

theorem mass_poly (f : ℤ[X]) (q : ℕ) : q ∣ mass f ↔ (q:ℤ[X]) ∣ f := by
  rw [mass_iff,← C_eq_natCast, C_dvd_iff_dvd_coeff]

abbrev ModP (q : ℕ) := (ZMod q)[X]
def red (q : ℕ) := mapRingHom (Int.castRingHom (ZMod q))

theorem mass_zero (f : ℤ[X]) (q : ℕ) : q ∣ mass f ↔ red q f = 0 := by
  rw [mass_iff]
  change _ ↔ f.map _ = 0
  constructor
  · intro h
    ext i
    rw [coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h i
  · intro h i
    have t := congrArg (fun f : ModP q => f.coeff i) h
    rw [coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at t
    exact t

@[simp] theorem redX (q : ℕ) : red q X = X := map_X _

theorem test (n q : ℕ) :
    q ∣ mass (F n) ↔ S (X : ModP q) X n = 0 := by
  rw [mass_zero,F,map_S,redX]

theorem pc (a b : ℕ) : (a : ModP b) = 0 ↔ b ∣ a := by
  rw [← C_eq_natCast,← map_zero (C : ZMod b →+* ModP b),
    C_injective.eq_iff,ZMod.natCast_eq_zero_iff]

theorem translate {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    S (X + C b) (X + C b) n = 0 ↔ S (X : R[X]) X n = 0 := by
  constructor
  · intro h
    have t := congrArg (compRingHom (X-C b)) h
    simpa [map_S] using t
  · intro h
    have t := congrArg (compRingHom (X+C b)) h
    simpa [map_S] using t

theorem monoD {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (D (X + C a) n).Monic := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D]
    apply ih.mul
    convert monic_X_add_C (a-n-1) using 1
    simp
    ring

theorem monoB {R : Type*} [CommRing R] (n : ℕ) :
    (B (X : R[X]) n).Monic := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [B]
    apply ih.mul
    simpa using monic_X_add_C (n:R)

end
end Shevelev
