import Partitions
import Mathlib.RingTheory.Ideal.Quotient.Basic

noncomputable section
namespace Profile
open Polynomial Finset


def E : Poly := 1+X+X^2

abbrev ModE := Poly ⧸ Ideal.span ({E^2} : Set Poly)
def f : Poly →+* ModE := Ideal.Quotient.mk _
def q : ModE := f X
def e : ModE := f E
def A (n : ℕ) := f (P n)

theorem E_eq {p r : Poly} : f p=f r ↔ E^2∣p-r :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem E_zero {p : Poly} : f p=0 ↔ E^2∣p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem e_eq : e=1+q+q^2 := by
  change f (1+X+X^2)=_
  rw [map_add,map_add,map_one,map_pow];rfl

theorem e2 : e^2=0 := by
  rw [e,← map_pow]
  exact E_zero.mpr (dvd_refl _)

theorem d_eq : q^3-1=(q-1)*e := by rw [e_eq];ring
theorem d2 : (q^3-1)^2=0 := by rw [d_eq,mul_pow,e2,mul_zero]
theorem de : (q^3-1)*e=0 := by rw [d_eq,mul_assoc,← sq,e2,mul_zero]

theorem q_cube (k : ℕ) : q^(3*k)=1+k*(q^3-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,ih]
    push_cast
    linear_combination (k:ModE)*d2

theorem cube_H (k r : ℕ) :
    f (H (3*k+r))=1+q^r+(q^r)^2+k*(q^3-1)*(q^r+2*(q^r)^2) := by
  rw [H,map_add,map_add,map_one,map_pow,map_pow,Nat.mul_comm 2,pow_mul,pow_add]
  change 1+q^(3*k)*q^r+(q^(3*k)*q^r)^2=_
  rw [q_cube]
  linear_combination ((k:ModE)*q^r)^2*d2

theorem cube_H0 (k : ℕ) : f (H (3*k))=3+3*k*(q^3-1) := by
  have hh := cube_H k 0
  rw [Nat.add_zero] at hh
  rw [hh];ring

theorem cube_H1 (k : ℕ) : f (H (3*k+1))=(3*k+1)*e := by
  rw [cube_H,e_eq]
  have h := e2
  rw [e_eq] at h
  linear_combination (k:ModE)*(2*q-3)*h

theorem cube_H2 (k : ℕ) : f (H (3*k+2))= -(3*k+2)*q*e := by
  rw [cube_H,e_eq]
  have h := e2
  rw [e_eq] at h
  linear_combination (1+(k:ModE)*(2*q^3-4*q^2+3*q))*h

theorem A_step (n : ℕ) : A (n+3)=f (H (n+3))*(A (n+2)-A n)+A n := by
  unfold A
  rw [step,map_add,map_mul,map_sub,map_one,map_sub];ring

end Profile
