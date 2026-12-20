import Affine

namespace Complementary

open Finset

/-- Number of marked terms in b, b+a, ..., b+(N-1)a. -/
def count (a b N : ℕ) := ∑ i ∈ range N, (bit (a*i+b)).toNat

theorem count_three (a b n : ℕ) :
    count a b (3*n+3) = count a b (3*n) + (bit (a*(3*n)+b)).toNat +
      (bit (a*(3*n+1)+b)).toNat + (bit (a*(3*n+2)+b)).toNat := by
  unfold count
  rw [sum_range_succ,sum_range_succ,sum_range_succ]

theorem perm_three {i j k : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : ℕ → ℕ) :
    f i + f j + f k = f 0 + f 1 + f 2 := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;> omega

theorem decimate {a b : ℕ} (ha : a%3 ≠ 0) :
    ∃ c d : ℕ, ∀ n, count a b (3*n) + count a c n + count (2*a) d n = 2*n := by
  obtain ⟨i,hi,ei⟩ := digit_select a b ha 0 (by decide)
  obtain ⟨j,hj,ej⟩ := digit_select a b ha 1 (by decide)
  obtain ⟨k,hk,ek⟩ := digit_select a b ha 2 (by decide)
  have ij : i ≠ j := by rintro rfl; omega
  have jk : j ≠ k := by rintro rfl; omega
  have ik : i ≠ k := by rintro rfl; omega
  refine ⟨(a*j+b)/3,2*((a*k+b)/3)+1,fun n => ?_⟩
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have p := perm_three hi hj hk ij jk ik (fun r => (bit (a*(3*n+r)+b)).toNat)
    simp only [Nat.add_zero] at p
    have zi : bit (a*(3*n+i)+b) = false := by
      rw [show a*(3*n+i)+b=3*(a*n)+(a*i+b) by ring]
      exact zero_mod _ (by omega)
    rw [zi,next_one _ _ _ _ ej,next_two _ _ _ _ ek,Bool.toNat_false] at p
    have t := inv_digit (a*n+(a*j+b)/3)
    have u := inv_digit (2*a*n+(2*((a*k+b)/3)+1))
    rw [Nat.mul_succ,count_three]
    unfold count at ih ⊢
    rw [sum_range_succ (n:=n),sum_range_succ (n:=n)]
    omega

theorem remainder (a b n : ℕ) :
    count a b (3*(n/3)) ≤ count a b n ∧ count a b n ≤ count a b (3*(n/3)) + n%3 := by
  let k := n/3
  have sub : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by unfold k; omega
  change count a b (3*k) ≤ _ ∧ _ ≤ count a b (3*k)+n%3
  have h := digit (a*(3*k)+b)
  have g := digit (a*(3*k+1)+b)
  rcases sub with e|e|e
  · rw [e]; omega
  · rw [e]; unfold count; rw [sum_range_succ]; omega
  rw [e]; unfold count; rw [sum_range_succ,sum_range_succ]; omega

def error (a b n : ℕ) : ℕ := (5*(count a b n : ℤ)-2*n).natAbs

theorem discrepancy {a : ℕ} (ha : a%3 ≠ 0) (b n s : ℕ) (hn : n ≤ 3^s) :
    error a b n + 6 ≤ 9*2^s := by
  induction s generalizing a b n with
  | zero =>
    rw [pow_zero] at hn
    interval_cases n
    · simp [error,count]
    have := digit b
    simp [error,count]
    omega
  | succ s ih =>
    rw [pow_succ] at hn ⊢
    obtain ⟨c,d,h⟩ := decimate (b:=b) ha
    have p := h (n/3)
    have r := remainder a b n
    have g := ih ha c (n/3) (by omega)
    have f := ih (by omega : (2*a)%3 ≠ 0) d (n/3) (by omega)
    unfold error at g f ⊢
    omega

theorem uniform_power {a : ℕ} (ha : a%3 ≠ 0) (b n : ℕ) :
    error a b n ^ 3 ≤ 6561*n^2 := by
  by_cases h0 : n=0
  · simp [error,count,h0]
  have ex : ∃ s : ℕ, n ≤ 3^s :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)⟩
  let s := Nat.find ex
  have hn : n ≤ 3^s := Nat.find_spec ex
  have h : 3^s ≤ 3*n := by
    cases hh : s with
    | zero => rw [pow_zero]; omega
    | succ t =>
      have low := Nat.find_min ex (show t < Nat.find ex by change t < s; omega)
      rw [pow_succ]
      omega
  calc
    error a b n ^ 3 ≤ (9*2^s)^3 := Nat.pow_le_pow_left (by have := discrepancy ha b n s hn; omega) _
    _ = 729*8^s := by rw [mul_pow,← pow_mul,Nat.mul_comm s, pow_mul]; rfl
    _ ≤ 729*9^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 729*(3^s)^2 := by rw [← pow_mul,Nat.mul_comm s,pow_mul]; rfl
    _ ≤ 729*(3*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

end Complementary
