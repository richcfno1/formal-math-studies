import Witness

noncomputable section
namespace Profile
open Polynomial Finset


def firstBit (j : ℕ) : Bit := if j%18=0 then 1 else 0
def nextBit (j : ℕ) : Bit := firstBit j+firstBit (j+1)+firstBit (j+2)
def thirdBit (j : ℕ) : Bit := nextBit j+nextBit (j+2)+nextBit (j+4)

theorem small_rows : ∀ j : Fin 18,
    firstBit j=row 0 j ∧ nextBit j=row 1 j ∧ thirdBit j=row 2 j := by decide +kernel

theorem read_h (n : ℕ) (p : Poly) (j : ℕ) :
    readAt (H n*p) j=readAt p j+readAt p (j+n)+readAt p (j+2*n) := by
  rw [H,add_mul,add_mul,one_mul,read_add,read_add,read_shift,read_shift]

theorem read_first (j : ℕ) : readAt (P 1) j=nextBit j := by
  rw [one,← mul_one (H 1),read_h,read_one,read_one,read_one]
  rfl

theorem read_three (j : ℕ) :
    readAt (P 0) j=row 0 j ∧ readAt (P 1) j=row 1 j ∧ readAt (P 2) j=row 2 j := by
  have hh := small_rows ⟨j%18,Nat.mod_lt _ (by decide)⟩
  change firstBit (j%18)=row 0 (j%18) ∧ nextBit (j%18)=row 1 (j%18) ∧
    thirdBit (j%18)=row 2 (j%18) at hh
  rw [start,read_one,read_first,two,← one,read_h,read_first,read_first,read_first]
  have hl (i : ℕ) : firstBit (j%18+i)=firstBit (j+i) := by
    unfold firstBit
    rw [show (j%18+i)%18=(j+i)%18 by omega]
  have hn (i : ℕ) : nextBit (j%18+i)=nextBit (j+i) := by
    unfold nextBit
    simp only [Nat.add_assoc,hl]
  have h1 : firstBit (j%18)=firstBit j := hl 0
  have h2 : nextBit (j%18)=nextBit j := hn 0
  have hr (n : ℕ) : row n (j%18)=row n j := by unfold row;rw [Nat.mod_mod]
  unfold thirdBit at hh
  rw [h1,h2,hn,hn,hr,hr,hr] at hh
  exact hh

theorem read_rows (n j : ℕ) : readAt (P n) j=row n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    match n with
    | 0 => exact (read_three j).1
    | 1 => exact (read_three j).2.1
    | 2 => exact (read_three j).2.2
    | n+3 =>
      rw [read_step]
      simp only [ih (n+2) (by omega),ih n (by omega)]
      exact (row_step n j).symm

theorem test_read (n j : ℕ) : test (P n) j=bitTest n j := by
  simp only [test,bitTest,read_rows]

theorem exclude (n : ℕ) (h : n%9≠7) : ¬Q∣P n := by
  obtain ⟨j,hh⟩ := signal_exists n
  rw [signal,ite_eq_right h,← test_read] at hh
  exact fun hd => hh (test_zero hd j)

theorem simple (n : ℕ) (h : n%9=7) : ¬Q^2∣P n := by
  obtain ⟨j,hh⟩ := signal_exists n
  rw [signal,ite_eq_left h,← read_rows,← read_rows] at hh
  exact fun hd => hh (test2_zero hd j)

theorem changes_nine (n : ℕ) (h : n%9=0) : ¬Q∣P n-P (n+9) := by
  obtain ⟨j,hh⟩ := change_exists n h
  intro hd
  apply hh
  rw [← test_read,← test_read]
  have ht := test_zero hd j
  unfold test at *
  simp only [read_sub] at ht
  linear_combination ht

end Profile
