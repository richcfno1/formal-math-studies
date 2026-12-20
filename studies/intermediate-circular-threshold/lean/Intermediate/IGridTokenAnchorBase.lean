import Intermediate.IGridTokenCount

/-!
# Recognizing batch anchors from the comparison bits

The bit at column x in the last row of a batch switches parity for
columns 5, 4, 3 of each advancing group. A mark is a pair of adjacent
ones followed three positions later by another pair of adjacent ones.
Only these four bits matter.
-/
namespace IGrid

def bits (m : Nat) (mask : Nat → Nat → Bool) (k x : Nat) :=
  if x < 6*m ∧ 3 ≤ x%6 ∧ mask k (x/6) = true
  then decide (x%2=1) else decide (x%2=0)

def reach (m A : Nat) := if A-6*m=3 then A+1 else 6*m+1

structure Trace (m A h B : Nat) (batch : Nat → Nat) (mask : Nat → Nat → Bool)
    (u : Nat → Bool) : Prop where
  ha : 26 ≤ A
  hh : 14 ≤ h
  hb : B = A*h
  lo : 6*m+2 ≤ A
  hi : A ≤ 6*m+7
  zero : batch 0 = 0
  step : ∀ k, batch k+B ≤ batch (k+1) ∧ batch (k+1) ≤ batch k+B+1
  top : ∀ k, mask k (m-1)=true
  outside : ∀ k l j, m≤j → mask k j = mask l j
  reg : ∀ k j, 6 ≤ j → j+A < B → u (batch k+j) = decide ((A-1-j%A)%2=0)
  last : ∀ k x, x<A → u (batch k+B-1-x) = bits m mask k x

namespace Trace
variable {m A h B : Nat} {batch : Nat → Nat} {mask : Nat → Nat → Bool}
  {u : Nat → Bool}
variable (s : Trace m A h B batch mask u)
include s

theorem room : 14*A ≤ B := by
  rw [s.hb,Nat.mul_comm 14]
  exact Nat.mul_le_mul_left A s.hh

theorem alternating (k j : Nat) (hj : 6 ≤ j) (lt : j+6*m < B) :
    u (batch k+j) = decide ((A-1-j%A)%2=0) := by
  by_cases early : j+A < B
  · exact s.reg k j hj early
  let x := B-1-j
  have hx : x < A := by omega
  have e : A*(h-1)+A = B := by
    rw [←Nat.mul_succ,show (h-1).succ=h by have := s.hh; omega,←s.hb]
  have mod : j%A = A-1-x := by
    rw [show j = A*(h-1)+(A-1-x) by omega,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : A-1-x<A)]
  rw [mod,show A-1-(A-1-x)=x by omega,
      show batch k+j=batch k+B-1-x by omega,s.last _ _ hx,
      bits,ite_eq_right (by omega)]

def Mark (u : Nat → Bool) (i : Nat) :=
  u i = true ∧ u (i+1) = true ∧ u (i+3) = true ∧ u (i+4) = true

theorem marked (k : Nat) : Mark u (anchor batch B (reach m A) k) := by
  have := s.ha
  have := s.lo
  have := s.hi
  have := s.room
  have g (x : Nat) (hx : 6*m-6 ≤ x) (lt : x < 6*m)
      (bit : x%6=5 ∨ x%6=3 ∨ x%6=2) : u (batch k+B-1-x) = true := by
    rw [s.last _ _ (by omega),bits,show x/6 = m-1 by omega,s.top]
    simp only [lt,true_and,and_true]
    split <;> simp only [decide_eq_true_eq] <;> omega
  have ordinary (x : Nat) (hx : 6*m ≤ x) (lt : x < A)
      (even : x%2=0) : u (batch k+B-1-x) = true := by
    rw [s.last _ _ lt,bits,ite_eq_right (by omega),decide_eq_true even]
  unfold Mark anchor reach
  split
  · have e : (B-A-1)%A = A-1 := by
      have e : A*(h-2)+A+A = B := by
        rw [← Nat.mul_succ,← Nat.mul_succ,show (h-2).succ.succ=h by have := s.hh;omega,←s.hb]
      rw [show B-A-1 = A*(h-2)+(A-1) by omega,Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : A-1<A)]
    refine ⟨?_,?_,?_,?_⟩
    · rw [show batch k+B-(A+1) = batch k+(B-A-1) by omega,
        s.reg _ _ (by omega) (by omega),e]
      simp
    · rw [show batch k+B-(A+1)+1 = batch k+B-1-(6*m+2) by omega]
      exact ordinary _ (by omega) (by omega) (by omega)
    · rw [show batch k+B-(A+1)+3 = batch k+B-1-6*m by omega]
      exact ordinary _ (by omega) (by omega) (by omega)
    · rw [show batch k+B-(A+1)+4 = batch k+B-1-(6*m-1) by omega]
      exact g _ (by omega) (by omega) (by omega)
  · refine ⟨?_,?_,?_,?_⟩
    · rw [show batch k+B-(6*m+1) = batch k+B-1-6*m by omega]
      exact ordinary _ (by omega) (by omega) (by omega)
    · rw [show batch k+B-(6*m+1)+1 = batch k+B-1-(6*m-1) by omega]
      exact g _ (by omega) (by omega) (by omega)
    · rw [show batch k+B-(6*m+1)+3 = batch k+B-1-(6*m-3) by omega]
      exact g _ (by omega) (by omega) (by omega)
    · rw [show batch k+B-(6*m+1)+4 = batch k+B-1-(6*m-4) by omega]
      exact g _ (by omega) (by omega) (by omega)

/-- Two adjacent ones in the alternating region require a row join.
The second pair cannot reach a changed bit before the anchor. -/
theorem no_early (k v : Nat) (start : batch k+6 ≤ v)
    (endpt : v < anchor batch B (reach m A) k) : ¬ Mark u v := by
  have := s.ha
  have := s.lo
  let j := v-batch k
  have hj : 6 ≤ j := by omega
  have he : v = batch k+j := by omega
  have hr : 6*m+1 ≤ reach m A := by unfold reach; split <;> omega
  unfold anchor at endpt
  intro hit
  rw [he,Mark,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,
      s.alternating k j hj (by omega),
      s.alternating k (j+1) (by omega) (by omega),decide_eq_true_eq,decide_eq_true_eq] at hit
  have hmod := Nat.mod_lt j (by omega : 0<A)
  rw [←Nat.mod_add_mod j A 1] at hit
  have last : j%A+1=A := by
    by_cases e : j%A+1 < A
    · rw [Nat.mod_eq_of_lt e] at hit
      omega
    omega
  rw [last,Nat.mod_self] at hit
  have mod : (j+1)%A=0 := by rw [← Nat.mod_add_mod,last,Nat.mod_self]
  have dvd : A ∣ B := ⟨h,s.hb⟩
  have cut := Nat.le_of_dvd (by omega : 0 < B-(j+1))
    (Nat.dvd_sub dvd (Nat.dvd_iff_mod_eq_zero.mpr mod))
  have room : j+4+6*m < B := by unfold reach at endpt;split at endpt <;> omega
  rw [s.alternating k (j+3) (by omega) (by omega),s.alternating k (j+4) (by omega) room,
    show j+3 = j+1+2 by omega,show j+4 = j+1+3 by omega,←Nat.mod_add_mod (j+1) A 2,
    ←Nat.mod_add_mod (j+1) A 3,mod,Nat.zero_add,Nat.zero_add,
    Nat.mod_eq_of_lt (by omega : 2<A), Nat.mod_eq_of_lt (by omega : 3<A),
    decide_eq_true_eq,decide_eq_true_eq] at hit
  omega

end Trace
end IGrid
