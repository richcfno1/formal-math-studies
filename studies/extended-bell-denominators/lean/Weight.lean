import Box
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ExtendedBell
open Finset


def IntegerAt (x : ℚ) := ∃ m : ℕ, x = (m:ℚ)
def Whole (f : ℕ → ℚ) := ∀ n : ℕ, IntegerAt (f n)

def Factorial (U : ℕ → ℕ) := ∀ a b : ℕ, U a * U b ∣ U (a+b)

variable {K L : Params} {S : ℕ → ℕ} {x y : ℚ}

theorem IntegerAt.nat (m : ℕ) : IntegerAt (m:ℚ) := ⟨m,rfl⟩

theorem IntegerAt.mul (a : IntegerAt x) (b : IntegerAt y) : IntegerAt (x*y) := by
  obtain ⟨m,rfl⟩ := a
  obtain ⟨n,rfl⟩ := b
  exact ⟨m*n,by simp⟩

theorem IntegerAt.add (a : IntegerAt x) (b : IntegerAt y) : IntegerAt (x+y) := by
  obtain ⟨m,rfl⟩ := a
  obtain ⟨n,rfl⟩ := b
  exact ⟨m+n,by simp⟩

theorem IntegerAt.sum {f : ℕ → ℚ} (u : Finset ℕ) (h : ∀ i ∈ u, IntegerAt (f i)) :
    IntegerAt (∑ i ∈ u, f i) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert a u ha ih =>
    rw [sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem Factorial.combine {U V : ℕ → ℕ} (u : Factorial U) (v : Factorial V) :
    Factorial (fun i => U i * V i) := by
  intro a b
  rw [mul_mul_mul_comm]
  exact Nat.mul_dvd_mul (u a b) (v a b)

theorem Factorial.box (m : ℕ) : Factorial (ExtendedBell.box m) := boxed m

theorem adjusted (h : Factorial (fun n => Q K n * S n)) (i j : ℕ)
    (v : IntegerAt (S i * B K i)) : IntegerAt ((S (i+j):ℚ) * (ker K i j * B K i)) := by
  obtain ⟨m,w⟩ := h i j
  have a := Q_pos K i
  have b := Q_pos K j
  have e : ((S (i+j):ℚ) * (ker K i j * B K i)) = (S i * B K i) * (↑(S j*m):ℚ) := by
    have t : (Q K (i+j):ℚ) * S (i+j) = (Q K i:ℚ) * S i * (Q K j*S j) * m :=
      by exact_mod_cast w
    rw [ker]
    push_cast
    field_simp
    linear_combination B K i * t
  rw [e]
  exact v.mul (IntegerAt.nat _)

theorem weighted (K : Params) (h : Factorial (fun n => Q K n * S n)) :
    Whole (fun n => S n * B K n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [initial,mul_one]; exact IntegerAt.nat _
    | succ n =>
      dsimp only
      rw [recursion,mul_sum]
      apply IntegerAt.sum
      intro i hi
      have u := mem_range.mp hi
      rw [mul_assoc,mul_left_comm]
      apply (IntegerAt.nat _).mul
      have v := adjusted h i (n-i+1) (ih _ u)
      rw [show i+(n-i+1)=n+1 by omega] at v
      exact v

theorem integral (h : Factorial (Q K)) : Whole (B K) := by
  simpa using weighted (S := fun _ => 1) K (by simpa using h)

theorem block (m : ℕ) : Whole (B (Multiset.range m)) := integral (Factorial.box m)

theorem repeated (h : Factorial (Q K)) (k : Factorial (Q L)) : Factorial (Q (K+L)) := by
  intro a b
  simp only [Q_add]
  exact h.combine k a b

end ExtendedBell
