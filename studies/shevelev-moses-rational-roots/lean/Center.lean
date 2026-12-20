import Journal
import Mathlib.Data.Nat.Squarefree

namespace Shevelev
noncomputable section
variable {R : Type*} [CommRing R]

def T (x : R) (m : ℕ) := 2*(x+m)*S x x m + D x m

theorem center (x : R) (m : ℕ) : O x m = T (x+m) m := by
  unfold T O E
  ring

theorem twice (x : R) (m : ℕ) : 2*S x x (m+1) = T x m + D x m := by
  rw [T,S]
  ring

@[simp] theorem startT (x : R) : T x 0 = 1 := by simp [T,S,D]

theorem nextT (x : R) (m : ℕ) :
    T x (m+1) = (x+(m+1))*T x m+2*x*D x m := by
  unfold T
  rw [S,D]
  push_cast
  ring

open Polynomial

def J (m : ℕ) := T (X:ℤ[X]) m

theorem topJ (m : ℕ) : Top (J m) m (2*m+1) := topO m

theorem massJ (m : ℕ) : mass (J m) = (2*m+1)/rad (2*m+1) := by
  have h (q : ℕ) : q ∣ mass (J m) ↔ q ∣ mass (O X m) := by
    rw [mass_zero,mass_zero,center,J,T,T,map_add,map_mul,map_mul,map_ofNat,map_add,
      map_natCast,map_S,map_D,redX,map_add,map_mul,map_mul,map_ofNat,map_add,
      map_natCast,map_S,map_D,map_add,map_natCast,redX]
    constructor
    · intro e
      have t := congrArg (compRingHom (X+(m:ModP q))) e
      rw [map_add,map_mul,map_mul,map_ofNat,map_add,map_natCast,map_S,map_D,map_zero] at t
      simpa only [show compRingHom (X+(m:ModP q)) X=X+↑m by simp] using t
    intro e
    have t := congrArg (compRingHom (X-(m:ModP q))) e
    rw [map_add,map_mul,map_mul,map_ofNat,map_add,map_natCast,map_S,map_D,map_zero,
      map_add,map_natCast,show compRingHom (X-(m:ModP q)) X=X-↑m by simp,
      sub_add_cancel] at t
    exact t
  rw [← formula (by omega : 0<2*m+1),odd_eq]
  exact Nat.dvd_antisymm ((h _).mp dvd_rfl) ((h _).mpr dvd_rfl)

theorem nextD (m : ℕ) :
    2*(D (X:ℤ[X]) (m+1)).coeff m = -((m:ℤ)+1)*(m+2) := by
  induction m with
  | zero => norm_num [D]
  | succ m ih =>
    rw [D,show (X:ℤ[X])-↑(m+1:ℕ)-1=X-C (↑(m+1:ℕ)+1) by simp; ring,
      mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,(topD (m+1)).2]
    push_cast
    linear_combination ih

theorem second (m : ℕ) :
    6*(J (m+1)).coeff m = (2*(m+1:ℤ)+1)*(m+1)*(m+2) := by
  induction m with
  | zero => norm_num [J,nextT,D]
  | succ m ih =>
    have e : J (m+1+1) =
        J (m+1)*X+J (m+1)*C ((m:ℤ)+2)+2*(D X (m+1)*X) := by
      rw [J,nextT,J,map_add,map_ofNat,C_eq_natCast]
      push_cast
      ring
    rw [e,coeff_add,coeff_add,coeff_mul_X,coeff_mul_C,coeff_ofNat_mul,coeff_mul_X,
      (topJ (m+1)).2]
    push_cast
    linear_combination ih + 6 * nextD m

end
end Shevelev
