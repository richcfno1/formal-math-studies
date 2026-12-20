import Reduce

namespace Floors

variable {m q a b c d e t : ℤ}

def totals (m q t : ℤ) : Prop :=
  (m = 3*q ∧ t = 5*q) ∨
  (m = 3*q+1 ∧ (t = 5*q+1 ∨ t = 5*q+2)) ∨
  (m = 3*q+2 ∧ (t = 5*q+3 ∨ t = 5*q+4))

theorem pair_tail (t a b c d e : ℤ) :
    a+b+c+d+4*e-4*t ≤ J t a b c d e := by
  unfold J
  have p1 := p3 (a+e-t)
  have p2' := p3 (b+e-t)
  have p3' := p3 (c+e-t)
  have p4 := p3 (d+e-t)
  have g1 := p2 (a+b-t)
  have g2 := p2 (a+c-t)
  have g3 := p2 (a+d-t)
  have g4 := p2 (b+c-t)
  have g5 := p2 (b+d-t)
  have g6 := p2 (c+d-t)
  omega

theorem small_four (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m-q)
    (h4 : a+b+c+d < m) (h : 3*q ≤ m) (h' : m ≤ 3*q+2) (hq : 1 ≤ q) :
    E m [a,b,c,d,e] < B m := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
    m=5 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1 ∧ d=1 := by omega
  have he' : e ≤ 4 := by omega
  interval_cases e <;> decide

theorem narrow (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (he : e ≤ m-q) (sum : t = a+b+c+d+e)
    (ht : 2*t ≤ 5*m) (h : 3*q ≤ m) (h' : m ≤ 3*q+2) (hq : 1 ≤ q)
    (hx : B m ≤ E m [a,b,c,d,e]) : e ≤ q+1 ∧ totals m q t := by
  have ht' : t < 2*m := by
    by_contra! ht'
    exact not_lt_of_ge hx (high ha hab hbc hcd hde he sum ht ht' h h' hq)
  have h4 : m ≤ a+b+c+d := by
    by_contra! h4
    exact not_lt_of_ge hx (small_four ha hab hbc hcd hde he h4 h h' hq)
  have g := low_est ha hab hbc hcd hde he sum ht'.le h4 h h' hq hx
  have pair := pair_bound ha hab hbc hcd hde he sum ht
  have pair1 : J m a b c d e ≤ 1 := by
    rcases g with g|g
    · omega
    rw [p0 (by omega : t-2*m-q ≤ 0), p1 (by omega)] at pair
    omega
  have tail := pair_tail (t-m) a b c d e
  obtain ⟨_,eq2⟩ := low_eq (by omega) hab hbc hcd hde (by omega) sum ht'.le h4 (by omega)
  have cases := B_cases h h' hq
  refine ⟨by omega, ?_⟩
  unfold totals
  omega

theorem exact_shapes {q a b c d e t m : ℤ}
    (ha : q ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (he : e ≤ q+1) (sum : t = a+b+c+d+e) (hq : 1 ≤ q) (tot : totals m q t) :
    E m [a,b,c,d,e] = B m := by
  have res := tot
  unfold totals at res
  have g := B_cases (m:=m) (by omega) (by omega) hq
  obtain ⟨eq1,_⟩ := low_eq (by omega) hab hbc hcd hde (by omega) sum
    (by omega : t ≤ 2*m) (by omega) (by omega)
  have j : J m a b c d e = 0 := by
    simp (disch := omega) only [J, p0, add_zero]
  rw [eq1,j]
  unfold U
  rcases res with ⟨_,_⟩ | ⟨_,s|s⟩ | ⟨_,s|s⟩ <;>
    simp (disch := omega) only [p0,p1] <;> omega

end Floors
