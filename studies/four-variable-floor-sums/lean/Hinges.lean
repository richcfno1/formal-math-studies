import Slope

namespace Floors

def P (x : ℤ) : ℤ := max x 0

theorem p0 {x : ℤ} (h : x ≤ 0) : P x = 0 := max_eq_right h
theorem p1 {x : ℤ} (h : 0 ≤ x) : P x = x := max_eq_left h
theorem p2 (x : ℤ) : 0 ≤ P x := le_max_right _ _
theorem p3 (x : ℤ) : x ≤ P x := le_max_left _ _
theorem p4 (x : ℤ) : P x = x + P (-x) := by unfold P; omega

theorem F_hinge {m x : ℤ} (hm : 0 < m) (hx : 0 ≤ x) (h : x ≤ 3*m) :
    F m x = P (x-m) + P (x-2*m) := by
  have A (u : ℤ) : F m u = F m (u-m) + (u-m) := by
    simpa using F_period m hm (u-m)
  by_cases h1 : x ≤ m
  · rw [F_initial m x hx h1, p0 (by omega), p0 (by omega), add_zero]
  by_cases h2 : x ≤ 2*m
  · rw [A, F_initial _ _ (by omega) (by omega), p1 (by omega), p0 (by omega)]
    omega
  rw [A, A (x-m), F_initial _ _ (by omega) (by omega), p1 (by omega), p1 (by omega)]
  omega

def J (m a b c d e : ℤ) : ℤ :=
  P (a+b-m) + P (a+c-m) + P (a+d-m) + P (a+e-m) +
  P (b+c-m) + P (b+d-m) + P (b+e-m) + P (c+d-m) + P (c+e-m) + P (d+e-m)

def U (t a b c d e : ℤ) : ℤ :=
  P (t-a-b) + P (t-a-c) + P (t-a-d) + P (t-a-e) +
  P (t-b-c) + P (t-b-d) + P (t-b-e) + P (t-c-d) + P (t-c-e) + P (t-d-e)

def L (t a b c d e : ℤ) : ℤ :=
  P (t-a) + P (t-b) + P (t-c) + P (t-d) + P (t-e)

variable {m a b c d e t : ℤ}

theorem U_rewrite (t a b c d e : ℤ) :
    U t a b c d e = J t a b c d e + 10*t - 4*(a+b+c+d+e) := by
  unfold U J
  rw [p4 (t-a-b), show -(t-a-b)=a+b-t by omega]
  rw [p4 (t-a-c), show -(t-a-c)=a+c-t by omega]
  rw [p4 (t-a-d), show -(t-a-d)=a+d-t by omega]
  rw [p4 (t-a-e), show -(t-a-e)=a+e-t by omega]
  rw [p4 (t-b-c), show -(t-b-c)=b+c-t by omega]
  rw [p4 (t-b-d), show -(t-b-d)=b+d-t by omega]
  rw [p4 (t-b-e), show -(t-b-e)=b+e-t by omega]
  rw [p4 (t-c-d), show -(t-c-d)=c+d-t by omega]
  rw [p4 (t-c-e), show -(t-c-e)=c+e-t by omega]
  rw [p4 (t-d-e), show -(t-d-e)=d+e-t by omega]
  omega

set_option maxHeartbeats 600000 in
theorem expand (hm : 0 < m) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m) (sum : t = a+b+c+d+e) (ht : t ≤ 3*m) :
    E m [a,b,c,d,e] = J m a b c d e - U (t-m) a b c d e - U (t-2*m) a b c d e +
      L (t-m) a b c d e + L (t-2*m) a b c d e - P (t-m) - P (t-2*m) := by
  subst t
  simp only [E, diff, zero_add, F_zero, F_initial m a ha (by omega),
    F_initial m b (by omega) (by omega), F_initial m c (by omega) (by omega),
    F_initial m d (by omega) (by omega), F_initial m e (by omega) he]
  simp (disch := omega) only [F_hinge hm]
  unfold J U L
  simp (disch := omega) only [p0]
  ring_nf

end Floors
