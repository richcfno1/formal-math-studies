import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Complementary

structure Pair (a b : ℕ → ℕ) : Prop where
  increaseA : StrictMono a
  increaseB : StrictMono b
  initial : b 0 = 1
  disjoint : ∀ i j, a i ≠ b j
  cover : ∀ x : ℕ, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  equation : ∀ n, a n = b (2*n) + b (4*n) + 1

def bit (n : ℕ) : Bool :=
  if n%3 = 0 then false
  else if n%3 = 1 then !(bit (n/3))
  else !(bit (2*(n/3)+1))
termination_by n
decreasing_by all_goals omega

theorem zero (n : ℕ) : bit (3*n) = false := by rw [bit]; simp

theorem one (n : ℕ) : bit (3*n+1) = !bit n := by
  rw [bit,ite_eq_right (by omega),ite_eq_left (by omega),show (3*n+1)/3=n by omega]

theorem two (n : ℕ) : bit (3*n+2) = !bit (2*n+1) := by
  rw [bit,ite_eq_right (by omega),ite_eq_right (by omega),show (3*n+2)/3=n by omega]

def A (n : ℕ) : ℕ := 7*n+3+(bit n).toNat

def B (n : ℕ) : ℕ :=
  7*(n/6) + (if n%6 < 2 then n%6+1 else if n%6 = 2 then 4-(bit (n/6)).toNat else n%6+2)

theorem digit (n : ℕ) : (bit n).toNat ≤ 1 := by cases bit n <;> decide

theorem inv_digit (n : ℕ) : (!bit n).toNat + (bit n).toNat = 1 := by cases bit n <;> decide

theorem A_mono : StrictMono A := by
  intro i j h
  unfold A
  have := digit i
  omega

theorem B_mono : StrictMono B := by
  intro i j h
  unfold B
  have d := digit (i/6)
  have e := digit (j/6)
  split_ifs <;> omega

theorem avoid (i j : ℕ) : A i ≠ B j := by
  unfold A B
  have d := digit i
  have e := digit (j/6)
  by_cases h : i = j/6
  · rw [h]
    split_ifs <;> omega
  split_ifs <;> omega

theorem cover (x : ℕ) (hx : 0 < x) : (∃ i, A i=x) ∨ (∃ j, B j=x) := by
  let n := (x-1)/7
  have g : 7*n+1 ≤ x ∧ x ≤ 7*n+7 := by unfold n; omega
  by_cases h : x = A n
  · exact Or.inl ⟨n,h.symm⟩
  right
  unfold A at h
  have d := digit n
  by_cases h1 : x ≤ 7*n+2
  · refine ⟨6*n + (x-7*n-1),?_⟩
    unfold B
    rw [ite_eq_left (by omega)]
    omega
  by_cases h2 : x ≤ 7*n+4
  · refine ⟨6*n+2,?_⟩
    unfold B
    rw [ite_eq_right (by omega),ite_eq_left (by omega),show (6*n+2)/6=n by omega]
    omega
  refine ⟨6*n + (x-7*n-2),?_⟩
  unfold B
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  omega

theorem equation (n : ℕ) : A n = B (2*n) + B (4*n) + 1 := by
  obtain ⟨k,h|h|h⟩ : ∃ k, n=3*k ∨ n=3*k+1 ∨ n=3*k+2 := ⟨n/3,by omega⟩
  · subst n
    rw [A,zero]
    unfold B
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    simp only [Bool.toNat_false]
    omega
  · subst n
    rw [A,one]
    unfold B
    rw [ite_eq_right (by omega),ite_eq_left (by omega),
      show 2*(3*k+1)/6=k by omega,ite_eq_right (by omega),ite_eq_right (by omega)]
    have := inv_digit k
    omega
  subst n
  rw [A,two]
  unfold B
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),show 4*(3*k+2)/6=2*k+1 by omega]
  have := inv_digit (2*k+1)
  omega

theorem solution : Pair A B :=
  ⟨A_mono,B_mono,by decide,avoid,cover,equation⟩

variable {a b c d : ℕ → ℕ}

theorem Pair.le_at (p : Pair a b) (q : Pair c d) (n : ℕ)
    (h : ∀ i, i < n → b i = d i) : d n ≤ b n := by
  by_contra! lt
  have hb := p.increaseB.monotone (Nat.zero_le n)
  rw [p.initial] at hb
  rcases q.cover (b n) hb with ⟨i,e⟩|⟨j,e⟩
  · rw [q.equation] at e
    have hi : 4*i < n := q.increaseB.lt_iff_lt.mp (by omega)
    apply p.disjoint i n
    rw [p.equation, h _ (by omega), h _ hi,e]
  have hj : j < n := q.increaseB.lt_iff_lt.mp (by omega)
  have := p.increaseB hj
  rw [h _ hj,e] at this
  omega

theorem Pair.unique (p : Pair a b) (q : Pair c d) : a=c ∧ b=d := by
  have h : b=d := by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      exact Nat.le_antisymm (q.le_at p n fun i hi => (ih i hi).symm) (p.le_at q n ih)
  refine ⟨?_,h⟩
  funext n
  rw [p.equation,q.equation,h]

theorem mark (p : Pair a b) (n : ℕ) : a n = 7*n+4 ↔ bit n = true := by
  rw [(p.unique solution).1,A]
  cases bit n <;> simp

end Complementary
