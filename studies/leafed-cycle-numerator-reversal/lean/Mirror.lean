import Integral

noncomputable section
namespace Leaf
open Polynomial Finset

def span : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k + (span k + span k)

theorem span_closed (k : ℕ) : span (k+1) = (k+1)*2^k := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [span,ih,pow_succ]
    ring

theorem span_pos {k : ℕ} (h : 1 ≤ k) : 0 < span k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [span_closed]
  positivity

def Sound (h : ℕ) (p : ℤ[X]) :=
  p.natDegree ≤ h ∧ (reflect h p = p ∨ reflect h p = -p)

theorem turn (n : ℕ) : reflect n (X^n : ℤ[X]) = 1 := by
  conv_lhs => arg 2; rw [← reflect_one]
  exact reflect_reflect

theorem minus (n : ℕ) :
    (1 - X^n : ℤ[X]).natDegree ≤ n ∧ reflect n (1-X^n : ℤ[X]) = -(1-X^n) := by
  refine ⟨(natDegree_sub_le _ _).trans ?_,?_⟩
  · simp
  rw [reflect_sub,reflect_one,turn]
  ring

theorem plus (k : ℕ) :
    (B k).natDegree ≤ 2^k ∧ reflect (2^k) (B k) = B k := by
  rw [B]
  refine ⟨(natDegree_add_le _ _).trans ?_,?_⟩
  · simp
  rw [reflect_add,reflect_one,turn,add_comm]

theorem squared {p : ℤ[X]} {h : ℕ} (e : Sound h p) :
    (p^2).natDegree ≤ h+h ∧ reflect (h+h) (p^2) = p^2 := by
  rw [sq,reflect_mul _ _ e.1 e.1]
  exact ⟨natDegree_mul_le.trans (add_le_add e.1 e.1),by
    rcases e.2 with l|l <;> simp [l]⟩

theorem T_sign (k : ℕ) : (T (k+1)).natDegree ≤ span (k+1) ∧
    reflect (span (k+1)) (T (k+1)) = -T (k+1) := by
  have e : Sound (span k) (T k) := by
    induction k with
    | zero => simp [Sound,T_zero,span,reflect_one]
    | succ k ih =>
      obtain ⟨l,u⟩ := minus (2^k)
      obtain ⟨a,b⟩ := squared ih
      rw [T_step,span]
      refine ⟨natDegree_mul_le.trans (add_le_add l a),Or.inr ?_⟩
      rw [reflect_mul _ _ l a,u,b,neg_mul]
  obtain ⟨l,u⟩ := minus (2^k)
  obtain ⟨a,b⟩ := squared e
  rw [T_step,span]
  refine ⟨natDegree_mul_le.trans (add_le_add l a),?_⟩
  rw [reflect_mul _ _ l a,u,b,neg_mul]

theorem Q_sign (k a : ℕ) : Sound (span k) (Q k a) := by
  induction k generalizing a with
  | zero => simp [Sound,Q,span,reflect_one]
  | succ k ih =>
    rw [Q]
    split
    · obtain ⟨l,u⟩ := plus k
      obtain ⟨v,b⟩ := squared (ih (a/2))
      rw [span]
      refine ⟨natDegree_mul_le.trans (add_le_add l v),Or.inl ?_⟩
      rw [reflect_mul _ _ l v,u,b]
    exact ⟨(T_sign _).1,Or.inr (T_sign _).2⟩

theorem Q_even_mirror (k j : ℕ) :
    reflect (span (k+1)) (Q (k+1) (2*j)) = Q (k+1) (2*j) := by
  obtain ⟨l,u⟩ := plus k
  obtain ⟨v,b⟩ := squared (Q_sign k j)
  rw [Q_even,span,reflect_mul _ _ l v,u,b]

def reflAdd (h : ℕ) : ℤ[X] →+ ℤ[X] where
  toFun := reflect h
  map_zero' := by simp
  map_add' := fun x y => reflect_add x y h

theorem reflAdd_apply (h : ℕ) (p : ℤ[X]) : reflAdd h p = reflect h p := rfl
end Leaf
