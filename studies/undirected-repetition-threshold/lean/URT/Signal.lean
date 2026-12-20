import URT.Base

namespace URT

/-- A move of n+1 keeps the phase unless the residue modulo n wraps. -/
theorem signalStep {n t : Nat} (h : t%n + 1 < n) :
    phase n (t + (n+1)) = phase n t := by
  have hn : 0 < n := by omega
  have hm : (t+1)%n = t%n+1 := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
  have hd : (t+1)/n = t/n := by
    apply Nat.div_eq_of_lt_le
    · have := Nat.div_add_mod t n
      rw [Nat.mul_comm]
      omega
    · have := Nat.div_add_mod t n
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t/n)]
      omega
  unfold phase
  rw [show t+(n+1) = t+1+n by omega,
    Nat.add_mod_right,Nat.add_div_right _ hn,hm,hd]
  congr 1
  omega

theorem signalResidue (n t r : Nat) :
    (t+n*(n+1)*r)%(n+1) = t%(n+1) := by
  rw [show n*(n+1)*r = (n+1)*(n*r) by grind,Nat.add_mul_mod_self_left]

theorem signalCycle {n : Nat} (hn : 0 < n) (t r : Nat) :
    phase n (t+n*(n+1)*r) = phase n t + r := by
  have h : t%n ≤ t/n+n := Nat.le_trans (Nat.le_of_lt (Nat.mod_lt t hn)) (Nat.le_add_left _ _)
  unfold phase
  rw [Nat.mul_assoc,Nat.add_mul_div_left _ _ hn,Nat.add_mul_mod_self_left]
  rw [Nat.add_right_comm, Nat.add_comm (t/n+n), Nat.add_sub_assoc h,
    Nat.add_comm ((n+1)*r),
    Nat.add_mul_div_left _ _ (by omega)]

/-- Signal from the least significant nonzero ternary digit. -/
def signal (x : Nat) : Bool :=
  if x = 0 then false
  else if x%3 = 0 then signal (x/3)
  else decide (x%3 = 2)
termination_by x
decreasing_by omega

theorem signalTriple (x : Nat) : signal (3*x) = signal x := by
  by_cases h : x = 0
  · rw [h]
  rw [signal,ite_eq_right (by omega),ite_eq_left (by omega),show (3*x)/3=x by omega]

theorem signalDistinguish {x y : Nat} (hx : x%3 = 1) (hy : y%3 = 2) :
    signal x ≠ signal y := by
  unfold signal
  simp [hx,hy,show x ≠ 0 by omega,show y ≠ 0 by omega]

theorem signalHit (x r : Nat) (hr : r%3 ≠ 0) :
    ∃ j, j < 3 ∧ signal (x+j) ≠ signal (x+j+r) := by
  by_cases h : r%3 = 1
  · refine ⟨(4-x%3)%3,by omega,signalDistinguish (by omega) (by omega)⟩
  · refine ⟨2-x%3,by omega,Ne.symm (signalDistinguish (by omega) (by omega))⟩

theorem signalPow {s : Nat} (hs : s%3 ≠ 0) (m : Nat) : (2^m*s)%3 ≠ 0 := by
  induction m with
  | zero => simpa using hs
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

/-- Every block of 3*s phases detects the displacement 2^m*s. -/
theorem signalWindow (m s : Nat) (hs : 0 < s) (x : Nat) :
    ∃ j, j < 3*s ∧ signal (x+j) ≠ signal (x+j+2^m*s) := by
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    by_cases h : s%3 = 0
    · let a := (x+2)/3
      let b := s/3
      have hb : s = 3*b := by unfold b;omega
      have ha : x ≤ 3*a ∧ 3*a < x+3 := by unfold a;omega
      obtain ⟨i,hi,H⟩ := ih b (by omega) (by omega) a
      refine ⟨3*a-x+3*i,by omega,?_⟩
      rw [show x+(3*a-x+3*i) = 3*(a+i) by omega, hb,
        show 3*(a+i)+2^m*(3*b) = 3*(a+i+2^m*b) by grind,
        signalTriple,signalTriple]
      exact H
    · obtain ⟨j,hj,H⟩ := signalHit x _ (signalPow h m)
      exact ⟨j,by omega,H⟩

/-- The first zero slot followed by every n-th zero slot reads one
phase at a time. Thus 3*s such samples occupy at most this many times. -/
theorem signalSpan {n m : Nat}
    (size : 3*n*(n+1) ≤ 2*(2^m) ∨ 12*n ≤ 2^m) (s : Nat) :
    n*(n+1)*(3*s) ≤ span n (2^m*s) := by
  unfold span
  cases size with
  | inl h =>
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    have H := Nat.mul_le_mul_right s h
    rw [show n*(n+1)*(3*s) = 3*n*(n+1)*s by grind,← Nat.mul_assoc 2]
    omega
  | inr h =>
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have H := Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_right s h)
    rw [show n*(n+1)*(3*s)*4 = (n+1)*(12*n*s) by grind]
    omega

theorem signalZero (n t : Nat) : ∃ j, j < n+1 ∧ (t+j)%(n+1) = 0 := by
  have h := Nat.mod_lt t (show 0 < n+1 by omega)
  by_cases hz : t%(n+1) = 0
  · exact ⟨0,Nat.succ_pos _,hz⟩
  refine ⟨n+1-t%(n+1),by omega,?_⟩
  rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega),Nat.mod_self]

def signalMerge {n m : Nat} (base : Base n (2^m)) (t : Nat) : Bool :=
  if t%(n+1) = 0 then signal (phase n t) else base.bit t

theorem signalAvoid {n m : Nat} (hn : 6 ≤ n)
    (size : 3*n*(n+1) ≤ 2*(2^m) ∨ 12*n ≤ 2^m)
    (base : Base n (2^m)) (t s : Nat) (hs : 0 < s) :
    ∃ j, j < span n (2^m*s) ∧
      signalMerge base (t+j) ≠ signalMerge base (t+j+n*(n+1)*(2^m*s)) := by
  obtain ⟨b,hb,h0⟩ := signalZero n t
  obtain ⟨a,ha,H⟩ := signalWindow m s hs (phase n (t+b))
  refine ⟨b+n*(n+1)*a,?_,?_⟩
  · apply Nat.lt_of_lt_of_le _ (signalSpan size s)
    have h1 : n+1 ≤ n*(n+1) := by
      simpa using Nat.mul_le_mul_right (n+1) (show 1 ≤ n by omega)
    have h2 := Nat.mul_le_mul_left (n*(n+1)) ha
    rw [Nat.mul_succ] at h2
    omega
  · rw [← Nat.add_assoc]
    have hp : 0 < n := by omega
    simp only [signalMerge,signalResidue,h0,ite_true,signalCycle hp]
    exact H

theorem upgrade {n m : Nat} (hn : 6 ≤ n)
    (size : 3*n*(n+1) ≤ 2*(2^m) ∨ 12*n ≤ 2^m)
    (base : Base n (2^m)) : Nonempty (Clock n) := by
  refine ⟨⟨signalMerge base,?_,?_⟩⟩
  · intro t ht
    simp only [signalMerge,Nat.add_mod_right,signalStep ht,base.step t ht]
  · intro t r hr
    by_cases h : 2^m ∣ r
    · obtain ⟨s,rfl⟩ := h
      exact signalAvoid hn size base t s (Nat.pos_of_ne_zero fun hs => by
        rw [hs,Nat.mul_zero] at hr
        exact Nat.lt_irrefl _ hr)
    · obtain ⟨j,hj,hv,H⟩ := base.avoid t r hr h
      refine ⟨j,hj,?_⟩
      simp only [signalMerge,signalResidue,ite_eq_right hv]
      exact H

end URT
