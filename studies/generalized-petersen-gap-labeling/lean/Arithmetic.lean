import Templates

namespace GP

variable {n k : ℤ}

theorem criterion (s j : ℤ) (sp : s%2=n%2) (jp : (k-j)%2=1)
    (m : (9*s ≤ n ∧ -n ≤ 3*(s*k-j*n) ∧ 3*(s*k-j*n) ≤ n) ∨
         (5*s ≤ n ∧ -n ≤ 5*(s*k-j*n) ∧ 5*(s*k-j*n) ≤ n) ∨
         (3*s ≤ n ∧ -n ≤ 9*(s*k-j*n) ∧ 9*(s*k-j*n) ≤ n))
    (hs : 0 ≤ s) : Found n k := by
  let a := (n-s)/2
  let d := (k-j-1)/2
  let b := a*k-n*d
  have A : 2*a=n-s := by dsimp [a]; omega
  have D : 2*d=k-j-1 := by dsimp [d]; omega
  have B : 2*b=n-(s*k-j*n) := by
    dsimp [b]
    linear_combination k*A - n*D
  refine ⟨a,b,d,by dsimp [b]; ring,?_⟩
  unfold Mode
  omega

theorem chooseStep (n d r u : ℤ) (hd : 3 ≤ d) (ht : 18*d ≤ n) (hu : 1 ≤ u) (hv : u ≤ 4) :
    ∃ s, s%u=r%u ∧ 0 ≤ s ∧ 3*s ≤ n ∧ s*d ≤ n ∧ n < s*d+u*d := by
  let z := (n/d-r)%u
  let s := n/d-z
  have L : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have R : z < u := Int.emod_lt_of_pos _ hu
  have H := Int.emod_add_mul_ediv (n/d-r) u
  change z+u*((n/d-r)/u)=_ at H
  have W : s%u=r%u := by
    rw [show s=r+u*((n/d-r)/u) from by dsimp [s]; omega,Int.add_mul_emod_self_left]
  have H1 := Int.emod_add_mul_ediv n d
  have H2 := Int.emod_nonneg n (show d ≠ 0 by omega)
  have H3 := Int.emod_lt_of_pos n (show 0 < d by omega)
  have J : s*d ≤ n := by
    dsimp [s]
    nlinarith
  have K : n < s*d+u*d := by
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_right (show z+1 ≤ u by omega) (show 0 ≤ d by omega)]
  have T : 0 ≤ s := by by_contra V; nlinarith
  exact ⟨s,W,T,by nlinarith,J,K⟩

theorem smallStep (hk : 4 ≤ k) (hs : 18*k ≤ n) (ke : k%2=0) : Found n k := by
  obtain ⟨s,sp,L,R,U,D⟩ := chooseStep n k n 2 (by omega) hs (by decide) (by decide)
  exact criterion s 1 sp (by omega) (Or.inr (Or.inr (by omega))) L

theorem nearHalf (hn : n%2=1) (hs : 36*k ≥ 17*n) (he : 2*k+1 < n) : Found n k := by
  obtain ⟨s,sp,L,R,U,D⟩ := chooseStep n (n-2*k) (2*k+3) 4 (by omega) (by omega)
    (by decide) (by decide)
  let j := (s-1)/2
  have T : 2*j=s-1 := by dsimp [j]; omega
  have W : 2*(s*k-j*n)=n-s*(n-2*k) := by linear_combination -n*T
  exact criterion s j (by omega) (by omega) (Or.inr (Or.inr (by omega))) L

theorem middle10 (hn : 54 ≤ n) (pn : n%2=1) (pk : k%2=0)
    (l : n ≤ 18*k) (r : 36*k ≤ 17*n) : Found n k := by
  by_cases e0 : 9*(17*k-1*n) ≤ n
  · exact criterion 17 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e1 : 9*(15*k-1*n) ≤ n
  · exact criterion 15 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e2 : 9*(13*k-1*n) ≤ n
  · exact criterion 13 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e3 : 9*(11*k-1*n) ≤ n
  · exact criterion 11 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e4 : 5*(9*k-1*n) ≤ n
  · exact criterion 9 1 (by omega) (by omega) (Or.inr (Or.inl (by omega))) (by decide)
  by_cases e5 : 3*(5*k-1*n) ≤ n
  · exact criterion 5 1 (by omega) (by omega) (Or.inl (by omega)) (by decide)
  by_cases e6 : 3*(3*k-1*n) ≤ n
  · exact criterion 3 1 (by omega) (by omega) (Or.inl (by omega)) (by decide)
  by_cases e7 : 9*(11*k-5*n) ≤ n
  · exact criterion 11 5 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  exact criterion 15 7 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)

theorem middle11 (hn : 54 ≤ n) (pn : n%2=1) (pk : k%2=1)
    (l : 0 ≤ k) (r : 36*k ≤ 17*n) : Found n k := by
  by_cases e0 : 3*(1*k-0*n) ≤ n
  · exact criterion 1 0 (by omega) (by omega) (Or.inl (by omega)) (by decide)
  by_cases e1 : 3*(5*k-2*n) ≤ n
  · exact criterion 5 2 (by omega) (by omega) (Or.inl (by omega)) (by decide)
  exact criterion 17 8 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)

theorem middle00 (hn : 54 ≤ n) (pn : n%2=0) (pk : k%2=0)
    (l : n ≤ 18*k) (r : 2*k ≤ n) : Found n k := by
  by_cases e0 : 9*(16*k-1*n) ≤ n
  · exact criterion 16 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e1 : 9*(14*k-1*n) ≤ n
  · exact criterion 14 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e2 : 9*(12*k-1*n) ≤ n
  · exact criterion 12 1 (by omega) (by omega) (Or.inr (Or.inr (by omega))) (by decide)
  by_cases e3 : 5*(10*k-1*n) ≤ n
  · exact criterion 10 1 (by omega) (by omega) (Or.inr (Or.inl (by omega))) (by decide)
  by_cases e4 : 3*(6*k-1*n) ≤ n
  · exact criterion 6 1 (by omega) (by omega) (Or.inl (by omega)) (by decide)
  by_cases e5 : 3*(4*k-1*n) ≤ n
  · exact criterion 4 1 (by omega) (by omega) (Or.inl (by omega)) (by decide)
  exact criterion 2 1 (by omega) (by omega) (Or.inl (by omega)) (by decide)

theorem large (hn : 54 ≤ n) (hk : 1 ≤ k) (r : 2*k+1 < n) (ne : k ≠ 2)
    (w : ¬(n%2=0 ∧ k%2=1)) : Found n k := by
  by_cases p : n%2=1
  · by_cases b : 36*k ≥ 17*n
    · exact nearHalf p b r
    by_cases j : k%2=1
    · exact middle11 hn p j (by omega) (by omega)
    by_cases d : 18*k ≤ n
    · exact smallStep (by omega) d (by omega)
    exact middle10 hn p (by omega) (by omega) (by omega)
  by_cases d : 18*k ≤ n
  · exact smallStep (by omega) d (by omega)
  exact middle00 hn (by omega) (by omega) (by omega) (by omega)

end GP
