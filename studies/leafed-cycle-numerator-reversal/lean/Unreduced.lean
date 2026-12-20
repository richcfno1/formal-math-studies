import Leafed

noncomputable section
namespace Leaf
open Polynomial Finset

def Reciprocal (p : ℤ[X]) := p ≠ 0 ∧ reflect p.natDegree p = p

theorem Reciprocal.mul {p q : ℤ[X]} (a : Reciprocal p) (b : Reciprocal q) :
    Reciprocal (p*q) := by
  refine ⟨mul_ne_zero a.1 b.1,?_⟩
  rw [natDegree_mul a.1 b.1,reflect_mul p q le_rfl le_rfl,a.2,b.2]

theorem Reciprocal.pow {p : ℤ[X]} (a : Reciprocal p) (n : ℕ) :
    Reciprocal (p^n) := by
  induction n with
  | zero => simp [Reciprocal,reflect_one]
  | succ n ih => rw [pow_succ]; exact ih.mul a

def V : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (B k)^(2^(k+1)-1) * V k ^ 2

def full (k : ℕ) := numerator k * V k

theorem V_reciprocal (k : ℕ) : Reciprocal (V k) := by
  induction k with
  | zero => simp [V,Reciprocal,reflect_one]
  | succ k ih =>
    have u : Reciprocal (B k) := by
      have h : (B k).natDegree = 2^k := by
        rw [B, natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
        rw [natDegree_one,natDegree_X_pow]
        positivity
      refine ⟨?_,by rw [h]; exact (plus _).2⟩
      intro e
      rw [e,natDegree_zero] at h
      exact (show 0 ≠ (2:ℕ)^k by positivity) h
    exact (u.pow _).mul (ih.pow 2)

theorem V_relation (k : ℕ) : T k * V k = (1 - X^(2^k) : ℤ[X])^(2^k-1) := by
  induction k with
  | zero => simp [T_zero,V]
  | succ k ih =>
    have h : (1 - X^(2^(k+1)) : ℤ[X]) = (1 - X^(2^k)) * B k := by
      rw [B,pow_succ 2 k,pow_mul]
      ring
    rw [V,T_step,h,mul_pow]
    calc
      _ = (1-X^(2^k)) * (T k * V k)^2 * B k^(2^(k+1)-1) := by ring
      _ = _ := by
        rw [ih,← pow_mul,← pow_succ']
        have h : (2^k - 1)*2 + 1 = 2^(k+1)-1 := by
          rw [pow_succ]; have : 0 < 2^k := by positivity
          omega
        rw [h]

theorem full_defect (k : ℕ) :
    defect (full (k+1)) = (1-X^(2^(k+1)))^(2^(k+1)-1) := by
  have u : numerator (k+1) ≠ 0 := by
    intro e
    have t := num_unit (k+1)
    rw [e,coeff_zero] at t
    exact zero_ne_one t
  obtain ⟨a,b⟩ := V_reciprocal (k+1)
  rw [defect,full,natDegree_mul u a,add_right_comm,
    reflect_mul _ _ (Nat.le_succ _) le_rfl,b,← sub_mul,Nat.succ_eq_add_one,exact_degree,corrected,V_relation]

theorem full_evaluation (k : ℕ) (q : ℂ) (b : ‖q‖ < 1) :
    HasSum (series (2^k) q) (aeval q (full k) / (1-q^(2^k))^(2^k)) := by
  have g : 1-q^(2^k) ≠ 0 := sub_ne_zero.mpr (fun e =>
    disk k b ((pole_iff k).mpr e.symm))
  obtain ⟨L,h,u⟩ := evaluates k q b
  have v : D k * V k = (1-X^(2^k))^(2^k) := by
    rw [D,mul_assoc,V_relation,← pow_succ',Nat.sub_add_cancel (show 0 < 2^k by positivity)]
  suffices aeval q (full k) / (1-q^(2^k))^(2^k) = L by rwa [this]
  have w := congrArg (aeval q) v
  simp only [map_mul,map_pow,map_sub,map_one,aeval_X] at w
  rw [div_eq_iff (pow_ne_zero _ g),← w,full,map_mul,← u]
  ring
end Leaf
