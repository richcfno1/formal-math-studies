import Lifting

namespace Shevelev
noncomputable section
open Polynomial

theorem unchanged {R : Type*} [CommRing R] (d : R[X]) (h : 2*d=0) (f : R[X]) :
    2 * compRingHom (X+d) f = 2 * f := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,mul_add,hp,hq,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,← mul_assoc,ih]
    simp only [show ∀ d : R[X], compRingHom d X = d from fun _ => by simp]
    linear_combination C a * X^n * h

theorem two_g {n : ℕ} {w g : ModP (2*n)}
    (h : Step X n w g) (hs : 2 ∣ mass (F n)) : g=0 := by
  have z : 2*(n:ModP (2*n))=0 := by
    rw [← Nat.cast_ofNat (R:=ModP (2*n)) (n:=2),← Nat.cast_mul,pc]
  have e := h.ss 1
  rw [one_mul,Nat.cast_one,one_mul,show (X : ModP (2*n))-↑n=X+↑n by
    linear_combination -z] at e
  obtain ⟨u,hu⟩ := transfer (q:=2*n) hs
  rw [Nat.cast_ofNat] at hu
  have t := congrArg (compRingHom (X+(n:ModP (2*n)))) hu
  rw [map_S,map_mul,map_ofNat,unchanged _ z] at t
  simp only [show ∀ d : ModP (2*n), compRingHom d X = d from fun _ => by simp] at t
  rw [e,hu] at t
  exact add_left_cancel (t.trans (add_zero _).symm)

theorem lift_two {n : ℕ} (hn : 2 ∣ n) (hs : 2 ∣ mass (F n)) :
    2*n ∣ mass (F (2*n)) ↔ n ∣ mass (F n) := by
  have e : (n:ModP (2*n))*n=0 := by
    rw [← Nat.cast_mul,pc]
    exact mul_dvd_mul hn dvd_rfl
  refine (expand_test (2*n) n 2 e ?_).trans (cancel_mass 2 n n (by decide))
  intro w g h _ _
  rw [two_g h hs]
  simp

theorem pow_two (e : ℕ) : 2^e ∣ mass (F (2^e)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases h : e=0
    · subst e
      rw [mass_poly]
      refine ⟨X,?_⟩
      norm_num [F,S,D]
      ring
    have u := dvd_pow_self 2 h
    rw [pow_succ',lift_two u (u.trans ih)]
    exact ih

end
end Shevelev
