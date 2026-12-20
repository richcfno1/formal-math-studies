import URT.Base

namespace URT.Finite

def low (n : Nat) := (1 <<< n : Nat)-1

def twice (w p : Nat) := (w &&& low p) ||| (w <<< p)

def lanes (a p : Nat) : Nat → Nat
  | 0 => 1 <<< a
  | m+1 => twice (lanes a p m) (2^m*p)

def reach (w k : Nat) : Nat → Nat
  | 0 => w
  | f+1 =>
    if k = 0 then w else
      let z := reach w (k/2) f
      z ||| (z >>> (k-k/2))

theorem low_bit (p i : Nat) : (low p).testBit i = decide (i < p) := by
  rw [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem twice_bit (w p i : Nat) (h : i < 2*p) :
    (twice w p).testBit i = w.testBit (i%p) := by
  by_cases hi : i < p
  · simp [twice, Nat.testBit_and, Nat.testBit_or, low_bit, Nat.testBit_shiftLeft, hi,
      show ¬ i ≥ p by omega, Nat.mod_eq_of_lt hi]
  · have l : p ≤ i := by omega
    simp [twice, Nat.testBit_and, Nat.testBit_or, low_bit, Nat.testBit_shiftLeft, hi, l,
      Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt (show i-p < p by omega)]

theorem lanes_bit (a p m i : Nat) (h : i < 2^m*p) :
    (lanes a p m).testBit i = decide (i%p = a) := by
  induction m generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h
    simp [lanes, Nat.shiftLeft_eq, Nat.testBit_two_pow, Nat.mod_eq_of_lt h, eq_comm]
  | succ m ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    rw [lanes, twice_bit _ _ _ h, ih _ (Nat.mod_lt _ (by omega)),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left p _)]

theorem reaches {w k f i : Nat} (h : (reach w k f).testBit i = true) :
    ∃ j, j ≤ k ∧ w.testBit (i+j) = true := by
  induction f generalizing i k with
  | zero => exact ⟨0,Nat.zero_le _,h⟩
  | succ f ih =>
    rw [reach] at h
    split at h
    · exact ⟨0,Nat.zero_le _,h⟩
    simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,le,eq⟩ := ih h
      exact ⟨j,by omega,eq⟩
    · obtain ⟨j,le,eq⟩ := ih h
      exact ⟨k-k/2+j,by omega,by rwa [show i+(k-k/2+j) = k-k/2+i+j by omega]⟩

def delta (w P d : Nat) := (w ^^^ (twice w P >>> d)) &&& low P

theorem delta_bit {w P i d : Nat} (hi : i < P) (hd : d < P) :
    (delta w P d).testBit i = (w.testBit i ^^ w.testBit ((i+d)%P)) := by
  simp only [delta, Nat.testBit_and, low_bit, decide_eq_true hi, Bool.and_true,
    Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm d i,twice_bit _ P (i+d) (by omega)]

def stepTest (n P w : Nat) : Bool :=
  let skip := lanes (n-1) n 16
  delta w P (n+1) ||| skip == skip

def differences (n P w r : Nat) :=
  let d := delta w P (n*(n+1)*r)
  d ^^^ (d &&& lanes 0 (n+1) 16)

def oneTest (n P w r : Nat) : Bool :=
  decide (span n r ≤ P) &&
  (reach (twice (differences n P w r) P) (span n r-1) 13 &&& low P == low P)

def certify (n T w : Nat) : Bool :=
  let P := n*(n+1)*T
  decide (n+1 < P ∧ P ≤ 2^16*n ∧ P ≤ 2^16*(n+1)) &&
  stepTest n P w && (List.range T).all (fun r => r == 0 || oneTest n P w r)

end URT.Finite
