import Exclude
import Mathlib.RingTheory.Ideal.Quotient.Basic

noncomputable section
namespace Profile
open Polynomial Finset


abbrev ModQ := Poly ⧸ Ideal.span ({Q} : Set Poly)
def red : Poly →+* ModQ := Ideal.Quotient.mk _
def u : ModQ := red X
def U (n : ℕ) := red (P n)

theorem Q_zero {p : Poly} : red p=0 ↔ Q∣p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem Q_eq {m n : ℕ} : U m=U n ↔ Q∣P m-P n :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem u3 : 1+u^3+u^6=0 := by
  have h := Q_zero.mpr (dvd_refl Q)
  change red (1+X^3+X^6)=0 at h
  rw [map_add,map_add,map_one,map_pow,map_pow] at h
  exact h

theorem u9 : u^9=1 := by linear_combination (u^3-1)*u3

theorem H_block (k r : ℕ) : red (H (9*k+r))=1+u^r+(u^r)^2 := by
  rw [H,map_add,map_add,map_one,map_pow,map_pow,Nat.mul_comm 2,pow_mul,pow_add,pow_mul]
  change 1+(u^9)^k*u^r+((u^9)^k*u^r)^2=_
  simp [u9]

theorem U_step (n : ℕ) : U (n+3)=U (n+2)+(red (H (n+3))-1)*(U (n+2)-U n) := by
  unfold U
  rw [step,map_add,map_mul,map_sub,map_one,map_sub]

theorem block (k : ℕ) : U (9*k+3)=U (9*k) ∧ U (9*k+6)=U (9*k) := by
  have h3 : red (H (9*k+3))=0 := by
    rw [H_block,← pow_mul]
    exact u3
  have h6 : red (H (9*k+6))=0 := by
    rw [H_block,← pow_mul,show 6*2=9+3 by decide,pow_add,u9]
    linear_combination u3
  have h1 : U (9*k+3)=U (9*k) := by rw [U_step,h3];ring
  exact ⟨h1,by rw [U_step (9*k+3),h6,h1];ring⟩

theorem cycle_step (k : ℕ) (h : U (9*k+1)=(1+u+u^2)*U (9*k)) :
    U (9*k+7)=0 := by
  obtain ⟨h3,h6⟩ := block k
  rw [U_step (9*k+4),U_step (9*k+1),h3,h6,h]
  rw [H_block k 7,H_block k 4]
  linear_combination (u^18 + u^17 - u^15 + u^13 + u^9 - u^3 + 1)*U (9*k)*u3

theorem cycle (k : ℕ) : U (9*k+7)=0 := by
  induction k with
  | zero =>
    apply cycle_step
    change red (P 1)=(1+u+u^2)*red (P 0)
    rw [one,start,map_one,mul_one]
    simpa using H_block 0 1
  | succ k ih =>
    apply cycle_step
    rw [show 9*(k+1)+1=9*k+7+3 by omega,U_step,ih,
      show 9*k+7+2=9*(k+1) by omega,show 9*k+7+3=9*(k+1)+1 by omega,H_block]
    ring

theorem nine (n : ℕ) : Q∣P n ↔ n%9=7 := by
  constructor
  · exact fun h => by by_contra hn;exact exclude n hn h
  intro h
  apply Q_zero.mp
  have he : n=9*(n/9)+7 := by omega
  exact he.symm ▸ cycle (n/9)

theorem nine_exact (n : ℕ) : (Q∣P n ∧ ¬Q^2∣P n) ↔ n%9=7 :=
  ⟨fun h => (nine n).mp h.1,fun h => ⟨(nine n).mpr h,simple n h⟩⟩

def chain (k : ℕ) := Q∣P (3*k)-P (3*k+3) ∧ Q∣P (3*k+3)-P (3*k+6)

theorem corrected (k : ℕ) : chain k ↔ k%3=0 := by
  unfold chain
  rw [← Q_eq,← Q_eq]
  obtain ⟨h3,h6⟩ := block (k/3)
  have hd : U (9*(k/3))≠U (9*(k/3)+9) := by
    rw [Ne,Q_eq]
    exact changes_nine _ (by omega)
  rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with hk|hk|hk
  · rw [show 3*k=9*(k/3) by omega,h3,h6];simp [hk]
  · rw [show 3*k=9*(k/3)+3 by omega,h3,h6];simp [hd,hk]
  rw [show 3*k=9*(k/3)+6 by omega,h6];simp [hd,hk]

theorem second_clause_false : ¬∀ k, chain k := fun h =>
  (by decide : 1%3≠0) ((corrected 1).mp (h 1))

end Profile
