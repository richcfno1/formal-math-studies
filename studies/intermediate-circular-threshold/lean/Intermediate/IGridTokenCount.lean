import Std

/-!
# Counting marked positions

On a grid with one anchor per batch, gaps are B or B+1. Thus a
translation matching two consecutive anchors preserves consecutiveness.
The comparison length is sufficient to include more than t/(16B)
complete groups of eight after discarding the margins at both ends.
-/
namespace IGrid

def anchor (batch : Nat → Nat) (B F k : Nat) := batch k+B-F

namespace Count

def Gap (B : Nat) (f : Nat → Nat) :=
  ∀ k, f k+B ≤ f (k+1) ∧ f (k+1) ≤ f k+B+1

variable {B : Nat} {f : Nat → Nat}

theorem growth (step : Gap B f) (k d : Nat) :
    f k+d*B ≤ f (k+d) ∧ f (k+d) ≤ f k+d*(B+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := step (k+d)
    rw [← Nat.add_assoc,Nat.succ_mul,Nat.succ_mul]
    omega

theorem mono (step : Gap B f) {j k : Nat} (h : j ≤ k) : f j ≤ f k := by
  have := growth step j (k-j)
  rw [Nat.add_sub_of_le h] at this
  omega

theorem locate (step : Gap B f) (hb : 2 ≤ B) (init : f 0 ≤ B) (i : Nat) :
    ∃ k, i ≤ f k ∧ f k ≤ i+B := by
  induction i with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ i ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases e : f k = i
    · have := step k
      exact ⟨k+1,by omega,by omega⟩
    · exact ⟨k,by omega,by omega⟩

theorem consecutive (step : Gap B f) (hb : 2 ≤ B) {k l q p : Nat}
    (eq : f k+p = f l) (eq' : f (k+1)+p = f q) : q = l+1 := by
  have a := step k
  by_cases e : q ≤ l
  · have := mono step e
    omega
  by_cases e' : l+2 ≤ q
  · have := mono step e'
    have := growth step l 2
    omega
  omega

theorem count {A t : Nat} (hb : 16 ≤ B) (hA : 5*A ≤ B) (ht : 64*B < t) :
    ∃ z : Nat, 2 ≤ z ∧ t < 16*z*B ∧ (8*z+8)*(B+1)+5*A ≤ t := by
  let k := t/(16*B)
  have pos : 0 < 16*B := by omega
  have hk : 4 ≤ k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have lo : k*(16*B) ≤ t := Nat.div_mul_le_self _ _
  have hi : t < (k+1)*(16*B) :=
    (Nat.div_lt_iff_lt_mul pos).mp (show k < k+1 by omega)
  have fk := Nat.mul_le_mul_right B hk
  have kB := Nat.mul_le_mul_left k hb
  rw [Nat.mul_comm k] at kB
  rw [Nat.mul_left_comm k] at lo
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hi
  refine ⟨k+1,by omega,hi,?_⟩
  rw [show 8*(k+1)+8 = 8*k+16 by omega,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc]
  omega

theorem window {A i t z : Nat} (step : Gap B f) (hb : 2 ≤ B) (init : f 0 ≤ B)
    (fit : (8*z+8)*(B+1)+5*A ≤ t) :
    ∃ a, ∀ j, j < 8*z → i+2*A ≤ f (8*a+j) ∧ f (8*a+j)+3*A < i+t := by
  obtain ⟨k,lo,hi⟩ := locate step hb init (i+2*A)
  let a := (k+7)/8
  refine ⟨a,?_⟩
  intro j hj
  have e := growth step k (8*a+j-k)
  rw [Nat.add_sub_of_le (by omega : k ≤ 8*a+j)] at e
  have mul := Nat.mul_le_mul_right (B+1) (show 8*a+j-k ≤ 8*z+7 by omega)
  rw [show 8*z+8 = (8*z+7)+1 by omega,Nat.succ_mul] at fit
  omega

theorem translate {k p D len : Nat} {mask : Nat → Nat → Bool}
    (step : Gap B f) (hb : 2 ≤ B)
    (eq : f k + p = f (k+D))
    (hit : ∀ j, j < len → ∃ l, f (k+j)+p = f l ∧ mask (k+j) = mask l) :
    ∀ j, j < len → f (k+j)+p = f (k+D+j) ∧ mask (k+j) = mask (k+D+j) := by
  intro j hj
  induction j with
  | zero =>
    obtain ⟨q,hq,me⟩ := hit 0 hj
    rw [Nat.add_zero] at hq
    have qe : q = k+D := by
      by_cases lt : q < k+D
      · have := mono step (show q+1 ≤ k+D by omega)
        have := step q
        omega
      by_cases gt : k+D < q
      · have := mono step (show k+D+1 ≤ q by omega)
        have := step (k+D)
        omega
      omega
    rw [qe] at hq me
    exact ⟨hq,me⟩
  | succ j ih =>
    obtain ⟨q,hq,me⟩ := hit (j+1) hj
    rw [←Nat.add_assoc] at hq me
    have qe := consecutive step hb (ih (by omega)).1 hq
    rw [qe] at hq me
    exact ⟨hq,me⟩

end Count
end IGrid
