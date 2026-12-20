import Digits

namespace Vertical

def row (h k P F : ℕ) := (10*((P-h)/9)+h)*10^k+(h*10^k-F)/9

structure Ready (h m k P F : ℕ) : Prop where
  digit : 0 < h ∧ h < 10
  large : 10000 ≤ 10^m
  lo : 97*10^m ≤ 100*P
  hi : 100*P ≤ 840*10^m
  small : 0 < F ∧ F < 10^k
  pmod : P%9=h%9
  fmod : F%9=h%9

namespace Ready
variable {h m k P F Q G : ℕ}

theorem head_eq (s : Ready h m k P F) : 9*((P-h)/9)+h=P := by
  have := s.digit
  have := s.large
  have := s.lo
  have := s.pmod
  omega

theorem end_eq (s : Ready h m k P F) : 9*((h*10^k-F)/9)+F=h*10^k := by
  have lt := s.small
  have pos := s.digit.1
  have ge : F ≤ h*10^k := by nlinarith
  have e : (h*10^k)%9=h%9 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    norm_num
  have := s.fmod
  omega

theorem fits (s : Ready h m k P F) : (h*10^k-F)/9 < 10^k := by
  have := s.end_eq
  have := s.small
  have := s.digit
  nlinarith [Nat.mul_le_mul_right (10^k) (show h ≤ 9 by omega)]

theorem leftDigits (s : Ready h m k P F) : Digits m ((P-h)/9) := by
  have := s.large
  have := s.head_eq
  have := s.lo
  have := s.hi
  have := s.digit
  constructor <;> omega

theorem size (s : Ready h m k P F) : Digits (m+1+k) (row h k P F) := by
  have t := s.leftDigits.lengthen (b:=h) (k:=1) s.digit.2
  rw [show 10^1=(10:ℕ) by rfl,mul_comm] at t
  exact t.lengthen s.fits

theorem row_eq (s : Ready h m k P F) : 9*row h k P F+F=10*P*10^k := by
  unfold row
  linear_combination (10*10^k)*s.head_eq + s.end_eq

theorem gap (s : Ready h m k P F) :
    row h k P F = (P-h)/9*10^k + (h*10^k-F)/9 + P*10^k := by
  unfold row
  linear_combination (10^k)*s.head_eq

theorem unique (s : Ready h m k P F) (t : Ready h m k Q G)
    (e : row h k P F=row h k Q G) : P=Q ∧ F=G := by
  have := split_unique s.fits t.fits e
  have := s.head_eq
  have := t.head_eq
  have := s.end_eq
  have := t.end_eq
  omega

theorem source (s : Ready h m k P F) (t : Ready h m k Q G) (lt : Q < P)
    (eq : P*G=Q*F) :
    Mark h (m+1+k) (row h k P F) (row h k Q G) k := by
  have ge := Nat.mul_le_mul_right (10^k) (show Q+1≤P from lt)
  have a : row h k Q G < row h k P F := by
    have := s.small
    nlinarith [s.row_eq,t.row_eq]
  refine ⟨s.size,t.size,a,by omega,(P-h)/9,(h*10^k-F)/9,(Q-h)/9,(h*10^k-G)/9,
    s.fits,t.fits,rfl,rfl,Nat.add_pos_left (Nat.mul_pos t.leftDigits.pos (by positivity)) _,?_⟩
  have c : row h k P F * Q = row h k Q G * P := by
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    linear_combination Q*s.row_eq - P*t.row_eq + eq
  apply Nat.add_right_cancel (m:=row h k P F*(Q*10^k))
  calc
    _ = row h k P F * row h k Q G := by rw [← mul_add,← t.gap]
    _ = _ := by
      rw [mul_comm,← mul_assoc (row h k P F) Q,c,mul_assoc (row h k Q G) P,← mul_add,←s.gap]

end Ready
end Vertical
