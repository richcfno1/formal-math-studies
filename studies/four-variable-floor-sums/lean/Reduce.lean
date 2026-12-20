import Energy

namespace Floors

def B (m : ℤ) : ℤ := if m%3 = 0 then m else max (m-2) 0

theorem B_cases {m q : ℤ} (h : 3*q ≤ m) (h' : m ≤ 3*q+2) (hq : 1 ≤ q) :
    (m = 3*q ∧ B m = 3*q) ∨ (m = 3*q+1 ∧ B m = 3*q-1) ∨
      (m = 3*q+2 ∧ B m = 3*q) := by
  unfold B
  split <;> omega

variable {m q a b c d e t v : ℤ}

theorem L_full (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (he : e ≤ v) : L v a b c d e = 5*v-(a+b+c+d+e) := by
  unfold L P
  omega

theorem high (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m-q) (sum : t = a+b+c+d+e)
    (ht : 2*t ≤ 5*m) (ht' : 2*m ≤ t) (h : 3*q ≤ m) (h' : m ≤ 3*q+2) (hq : 1 ≤ q) :
    E m [a,b,c,d,e] < B m := by
  have g := B_cases h h' hq
  rw [expand (by omega) (by omega) hab hbc hcd hde (by omega) sum (by omega),
    L_full hab hbc hcd hde (by omega : e ≤ t-m),
    p1 (by omega : 0 ≤ t-m), p1 (by omega : 0 ≤ t-2*m), U_rewrite (t-m)]
  have b1 := singles ha hab hbc hcd hde he (v:=t-2*m) (by omega) (by omega)
  have b2 := U_pos (t-2*m) a b c d e
  have b3 := pair_bound ha hab hbc hcd hde he sum ht
  by_cases ht0 : t = 2*m
  · rw [show t-2*m-q= -q by omega, p0 (by omega)] at b1
    rw [show t-m=m by omega]
    omega
  have b4 := J_pos (t-m) a b c d e
  rw [p1 (by omega : 0 ≤ t-m-3*q)] at b3
  by_cases split : t-2*m ≤ q
  · rw [p0 (by omega)] at b1 b3
    omega
  rw [p1 (by omega)] at b1 b3
  omega

theorem low_eq (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m) (sum : t = a+b+c+d+e)
    (ht : t ≤ 2*m) (h4 : m ≤ a+b+c+d) (hm : 0 < m) :
    E m [a,b,c,d,e] = 3*t-4*m+J m a b c d e - U (t-m) a b c d e ∧
    E m [a,b,c,d,e] = 6*m-3*t+J m a b c d e - J (t-m) a b c d e := by
  rw [expand hm ha hab hbc hcd hde he sum (by omega), L_full hab hbc hcd hde
    (by omega : e ≤ t-m), p1 (by omega : 0 ≤ t-m), p0 (by omega : t-2*m ≤ 0)]
  have aux : U (t-2*m) a b c d e = 0 ∧ L (t-2*m) a b c d e = 0 := by
    simp (disch := omega) only [U,L,p0,add_zero, and_self]
  rw [aux.1,aux.2,U_rewrite (t-m)]
  omega

theorem low_est (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m-q) (sum : t = a+b+c+d+e)
    (ht : t ≤ 2*m) (h4 : m ≤ a+b+c+d) (h : 3*q ≤ m) (h' : m ≤ 3*q+2) (hq : 1 ≤ q)
    (hx : B m ≤ E m [a,b,c,d,e]) :
    (t ≤ m+3*q ∧ 5*m-2 ≤ 3*t ∧ 3*t ≤ 5*m+2 ∧ J m a b c d e = 0) ∨
    (m=5 ∧ q=1 ∧ t=9) := by
  have pair := pair_bound ha hab hbc hcd hde he sum (by omega)
  rw [p0 (by omega : t-2*m-q ≤ 0)] at pair
  obtain ⟨eq1,eq2⟩ := low_eq (by omega) hab hbc hcd hde (by omega) sum ht h4 (by omega)
  have d1 := U_pos (t-m) a b c d e
  have d2 := J_pos (t-m) a b c d e
  have d3 := J_pos m a b c d e
  have g := B_cases h h' hq
  by_cases h0 : t ≤ m+3*q
  · rw [p0 (by omega)] at pair
    omega
  rw [p1 (by omega)] at pair
  rcases g with g | g | g
  · omega
  · omega
  · by_cases q1 : q = 1 <;> omega

end Floors
