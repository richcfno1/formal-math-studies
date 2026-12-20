import Partitions
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Profile
open Polynomial Finset


abbrev Bit := ZMod 2

/-- Parity of the coefficients in the class -j modulo 18. -/
def readAt (p : Poly) (j : ℕ) : Bit :=
  p.sum (fun i c => if (i+j)%18=0 then (c:Bit) else 0)

theorem read_add (p q : Poly) (j : ℕ) :
    readAt (p+q) j=readAt p j+readAt q j := by
  apply Polynomial.sum_add_index
  · intro i;simp
  intro i b c
  split <;> simp

theorem read_zero (j : ℕ) : readAt 0 j=0 := by simp [readAt]

theorem read_sub (p q : Poly) (j : ℕ) :
    readAt (p-q) j=readAt p j-readAt q j := by
  rw [eq_sub_iff_add_eq,← read_add,sub_add_cancel]

theorem read_mono (n : ℕ) (a : ℤ) (j : ℕ) :
    readAt (monomial n a) j=if (n+j)%18=0 then (a:Bit) else 0 := by
  apply Polynomial.sum_monomial_index
  simp

theorem read_one (j : ℕ) : readAt 1 j=if j%18=0 then 1 else 0 := by
  simpa using read_mono 0 1 j

theorem read_shift (n : ℕ) (p : Poly) (j : ℕ) :
    readAt (X^n*p) j=readAt p (j+n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,read_add,read_add,hp,hq]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,← mul_assoc,mul_comm _ (C _),mul_assoc,← pow_add,
      C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,read_mono,read_mono]
    rw [show n+m+j=m+(j+n) by omega]

theorem read_period (p : Poly) (j : ℕ) : readAt p (j+18)=readAt p j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [read_add,read_add,hp,hq]
  | monomial m a => rw [read_mono,read_mono,← Nat.add_assoc,Nat.add_mod_right]

def Q : Poly := 1+X^3+X^6

def test (p : Poly) (j : ℕ) := readAt p j+readAt p (j+3)+readAt p (j+9)+readAt p (j+12)

theorem twice (v : Bit) : v+v=0 := by
  have : (2:Bit)=0 := by decide
  rw [← two_mul,this,zero_mul]

theorem test_zero {p : Poly} (h : Q∣p) (j : ℕ) : test p j=0 := by
  obtain ⟨q,rfl⟩ := h
  have he (i : ℕ) : readAt (Q*q) i=readAt q i+readAt q (i+3)+readAt q (i+6) := by
    rw [Q,add_mul,add_mul,one_mul,read_add,read_add,read_shift,read_shift]
  rw [test,he,he,he,he]
  simp only [Nat.add_assoc]
  norm_num
  rw [read_period]
  linear_combination twice (readAt q j) + twice (readAt q (j+3)) +
    twice (readAt q (j+6)) + twice (readAt q (j+9)) +
    twice (readAt q (j+12)) + twice (readAt q (j+15))

theorem test2_zero {p : Poly} (h : Q^2∣p) (j : ℕ) : readAt p j+readAt p (j+6)=0 := by
  obtain ⟨q,rfl⟩ := h
  have he (i : ℕ) :
      readAt (Q^2*q) i=readAt q i+readAt q (i+6)+readAt q (i+12) := by
    have eq : Q^2*q=q+X^6*q+X^12*q+
        ((X^3*q+X^6*q+X^9*q)+(X^3*q+X^6*q+X^9*q)) := by rw [Q];ring
    rw [eq,read_add,read_add _ (X^12*q),read_add q,read_add _ (X^3*q+X^6*q+X^9*q),
      twice,add_zero,read_shift,read_shift]
  rw [he,he]
  simp only [Nat.add_assoc]
  norm_num
  rw [read_period]
  linear_combination twice (readAt q j) + twice (readAt q (j+6)) + twice (readAt q (j+12))

theorem read_step (n j : ℕ) :
    readAt (P (n+3)) j=readAt (P (n+2)) j+
      ((readAt (P (n+2)) (j+(n+3))-readAt (P n) (j+(n+3)))+
        (readAt (P (n+2)) (j+2*(n+3))-readAt (P n) (j+2*(n+3)))) := by
  rw [step,H,show (1+(X:Poly)^(n+3)+X^(2*(n+3))-1)=X^(n+3)+X^(2*(n+3)) by ring,
    add_mul,read_add,read_add,read_shift,read_shift,read_sub,read_sub]

end Profile
