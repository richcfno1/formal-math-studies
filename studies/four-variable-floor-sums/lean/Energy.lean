import Hinges

namespace Floors

variable {m q a b c d e t v : ℤ}

theorem cap {x y : ℤ} (hx : x ≤ y) (h : 0 ≤ y) : P x ≤ y := by
  unfold P
  omega

theorem J_pos (m a b c d e : ℤ) : 0 ≤ J m a b c d e := by
  unfold J
  repeat' first | apply add_nonneg | apply p2

theorem U_pos (t a b c d e : ℤ) : 0 ≤ U t a b c d e := by
  unfold U
  repeat' first | apply add_nonneg | apply p2

/-- In a box [q,m-q] with total mass at most 5m/2, the
    pair excess is bounded by two positive parts. -/
theorem pair_bound (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m-q) (sum : t = a+b+c+d+e)
    (ht : 2*t ≤ 5*m) :
    J m a b c d e ≤ P (t-m-3*q) + P (t-2*m-q) := by
  unfold J
  by_cases star : c+d ≤ m
  · simp (disch := omega) only [p0]
    by_cases small : d+e ≤ m
    · simp (disch := omega) only [p0]
      have := p2 (t-m-3*q)
      have := p2 (t-2*m-q)
      omega
    rw [p1 (show 0 ≤ d+e-m by omega)]
    have g (x : ℤ) (hx : q ≤ x) : P (x+e-m) ≤ x-q := cap (by omega) (by omega)
    have g1 := g a ha
    have g2 := g b (by omega)
    have g3 := g c (by omega)
    have g4 := p3 (t-m-3*q)
    have g5 := p2 (t-2*m-q)
    omega
  have g1 := p3 (t-m-3*q)
  have g2 := p3 (t-2*m-q)
  by_cases triangle : b+c ≤ m
  · simp (disch := omega) only [p0, p1]
    have g (x y : ℤ) (hx : q ≤ x) (hy : y ≤ m-q) : P (x+y-m) ≤ x-q := cap (by omega) (by omega)
    have g3 := g a d ha (by omega)
    have g4 := g a e ha he
    have g5 := g b d (by omega) (by omega)
    have g6 := g b e (by omega) he
    omega
  simp (disch := omega) only [p0, p1]
  have g (x : ℤ) (hx : x ≤ m-q) : P (a+x-m) ≤ a-q := cap (by omega) (by omega)
  have g3 := g b (by omega)
  have g4 := g c (by omega)
  have g5 := g d (by omega)
  have g6 := g e he
  omega

theorem singles (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m-q) (sum : v + 2*m = a+b+c+d+e)
    (hv : 2*v ≤ m) :
    L v a b c d e ≤ 2 * P (v-q) := by
  unfold L P
  omega

end Floors
