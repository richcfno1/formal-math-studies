import Radical
import Identities

namespace Shevelev
noncomputable section
open Polynomial

variable {R : Type*} [CommRing R]
def shift (f : R[X]) := f.comp (X+1)
def ell (m : ℕ) : R[X] := ∏ i ∈ Finset.range m, (X+(i:R[X])+1)

def Source (f : ℕ → R[X]) : Prop :=
  f 1 = 1 ∧ f 2 = 1 ∧
  (∀ m : ℕ, 1 ≤ m →
    4*(2*X+(2*(m:R[X])+1))*f (2*m+2) =
      2*(X+(2*(m:R[X])+1))*f (2*m+1)+(2*X+(2*(m:R[X])+1))*shift (f (2*m+1))+
      (4*X+(2*(m:R[X])+1))*ell m) ∧
  (∀ m : ℕ, 4*f (2*m+3) =
      4*(X+(2*(m:R[X])+2))*f (2*m+2)+2*(2*X+(2*(m:R[X])+2)+1)*shift (f (2*m+2))+
      (4*X+(2*(m:R[X])+2))*ell m)

theorem ell_eq (m : ℕ) : ell (R:=ℤ) m = B (X+1) m := by
  unfold ell
  induction m with
  | zero => simp [B]
  | succ m ih => rw [Finset.prod_range_succ,B,ih]; ring

theorem shift_even (m : ℕ) : shift (R:=ℤ) (E X m) = E (X+1) m := by
  change compRingHom (X+1) (E X m) = _
  simp [E,map_S]

theorem shift_odd (m : ℕ) : shift (R:=ℤ) (O X m) = O (X+1) m := by
  change compRingHom (X+1) (O X m) = _
  unfold O E
  rw [map_add,map_mul,map_mul,map_ofNat,map_add,map_mul,map_ofNat,map_natCast,
    map_S,map_D,map_add,map_natCast]
  simp

theorem sourceP : Source P := by
  refine ⟨by norm_num [P,O,E,S,D],by norm_num [P,E,S,D],?_,?_⟩
  · intro m _
    rw [show 2*m+2=2*(m+1) by omega,even_eq,odd_eq,shift_odd,ell_eq]
    exact odd_rule X m
  · intro m
    rw [show 2*m+3=2*(m+1)+1 by omega,show 2*m+2=2*(m+1) by omega,
      even_eq,odd_eq,shift_even,ell_eq]
    exact even_rule X m

theorem determine [IsDomain R] [CharZero R] {f g : ℕ → R[X]} (h : Source f) (j : Source g) (n : ℕ) :
    f (n+1) = g (n+1) := by
  induction n with
  | zero => exact h.1.trans j.1.symm
  | succ n ih =>
    rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
    · by_cases u : m=0
      · subst m
        exact h.2.1.trans j.2.1.symm
      have t := h.2.2.1 m (by omega)
      rw [ih,← j.2.2.1 m (by omega)] at t
      have nz : 2*X+(2*(m:R[X])+1)≠0 := by
        intro q
        have v := congrArg (eval (0:R)) q
        simp at v
        have e : (↑(2*m+1:ℕ):R) ≠ 0 := by exact_mod_cast (by omega : 2*m+1 ≠ 0)
        exact e (by push_cast; exact v)
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) nz) t
    · have t := h.2.2.2 m
      rw [ih,← j.2.2.2 m] at t
      exact mul_left_cancel₀ (by norm_num : (4:R[X]) ≠ 0) t

theorem unique {f : ℕ → ℤ[X]} (h : Source f) (n : ℕ) :
    f (n+1) = P (n+1) := determine h sourceP n

def conjectureOne : Prop :=
  ∀ f : ℕ → ℤ[X], Source f → ∀ n, 0 < n → mass (f n) = n / rad n

theorem conjecture : conjectureOne := by
  rintro f h (_|n) hn
  · omega
  rw [unique h,formula hn]

theorem all_coefficients (f : ℕ → ℤ[X]) (h : Source f) (n : ℕ) (hn : 0<n)
    (p : ℕ) (hp : p.Prime) (e : ℕ) :
    (∀ j, (p:ℤ)^(e+1) ∣ (f n).coeff j) ↔ p^(e+2) ∣ n := by
  cases n with
  | zero => omega
  | succ n => rw [unique h,← exponent hp,mass_iff,Nat.cast_pow]

theorem baseChange (a : ℤ →+* R) : Source (fun n => (P n).map a) := by
  refine ⟨by dsimp only; rw [sourceP.1,Polynomial.map_one],by dsimp only; rw [sourceP.2.1,Polynomial.map_one],?_,?_⟩
  · intro m hm
    have t := congrArg (Polynomial.map a) (sourceP.2.2.1 m hm)
    simpa [shift,ell,map_comp,Polynomial.map_prod] using t
  · intro m
    have t := congrArg (Polynomial.map a) (sourceP.2.2.2 m)
    simpa [shift,ell,map_comp,Polynomial.map_prod] using t

theorem rational (g : ℕ → ℚ[X]) (h : Source g) (n : ℕ) (hn : 0<n) :
    ∃ f : ℤ[X], f.map (Int.castRingHom ℚ) = g n ∧ mass f = n / rad n := by
  refine ⟨P n,?_,formula hn⟩
  cases n with
  | zero => omega
  | succ n => exact determine (baseChange _) h n

end
end Shevelev
