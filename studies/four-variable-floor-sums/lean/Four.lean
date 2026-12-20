import Classify

namespace Floors

/-- The original length-four summand, grouped by subset size. -/
theorem four_expansion (m a b c d : ℤ) (K : ℕ) :
    S m [a,b,c,d] K =
    ∑ i ∈ Finset.range (K+1),
      ((((i:ℤ)+a+b+c+d)/m)
       - (((i:ℤ)+a+b+c)/m + ((i:ℤ)+a+b+d)/m + ((i:ℤ)+a+c+d)/m + ((i:ℤ)+b+c+d)/m)
       + (((i:ℤ)+a+b)/m + ((i:ℤ)+a+c)/m + ((i:ℤ)+a+d)/m +
          ((i:ℤ)+b+c)/m + ((i:ℤ)+b+d)/m + ((i:ℤ)+c+d)/m)
       - (((i:ℤ)+a)/m + ((i:ℤ)+b)/m + ((i:ℤ)+c)/m + ((i:ℤ)+d)/m)
       + (i:ℤ)/m) := by
  unfold S
  apply Finset.sum_congr rfl
  intro i _
  simp only [diff]
  omega

variable {m a b c d : ℤ} {K : ℕ}

theorem sharp_bound (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m)
    (hc : 0 ≤ c ∧ c < m) (hd : 0 ≤ d ∧ d < m) (hk : (K:ℤ) < m) :
    -B m ≤ S m [a,b,c,d] K ∧
    (S m [a,b,c,d] K = -B m ↔ optimal m [(K:ℤ)+1,a,b,c,d]) := by
  have hm : 0 < m := by omega
  have h : Box m [(K:ℤ)+1,a,b,c,d] := by simp [Box]; omega
  have H := maximum hm h
  rw [identity m hm [a,b,c,d] K] at H
  exact ⟨by omega, (show S m [a,b,c,d] K = -B m ↔ -S m [a,b,c,d] K = B m by omega).trans H.2⟩

/-- The separate lower-bound conjecture in §4 of Thanatipanonda and Wong. -/
theorem four_conjecture (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m)
    (hc : 0 ≤ c ∧ c < m) (hd : 0 ≤ d ∧ d < m) (hk : (K:ℤ) < m) :
    -3 * (m/3) ≤ S m [a,b,c,d] K := by
  have h := (sharp_bound ha hb hc hd hk).1
  unfold B at h
  split at h <;> omega

/-- The n = 4 case of Conjecture 17(1), including exclusivity. -/
theorem thirds {q : ℤ} (hm : m = 3*q)
    (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m)
    (hc : 0 ≤ c ∧ c < m) (hd : 0 ≤ d ∧ d < m) (hk : (K:ℤ) < m) :
    S m [a,b,c,d] K = -m ↔
    (a=q ∧ b=q ∧ c=q ∧ d=q ∧ (K:ℤ)=q-1) ∨
    (a=2*q ∧ b=2*q ∧ c=2*q ∧ d=2*q ∧ (K:ℤ)=2*q-1) := by
  have H := (sharp_bound ha hb hc hd hk).2
  have bnd : B m = m := by unfold B; split <;> omega
  rw [bnd] at H
  rw [H,optimal,ite_eq_right (by omega)]
  simp [side,totals]
  omega

theorem attained (m : ℤ) (hm : 0 < m) :
    ∃ (a b c d : ℤ) (K : ℕ), (0 ≤ a ∧ a < m) ∧ (0 ≤ b ∧ b < m) ∧
      (0 ≤ c ∧ c < m) ∧ (0 ≤ d ∧ d < m) ∧ (K:ℤ) < m ∧ S m [a,b,c,d] K = -B m := by
  by_cases h2 : m ≤ 2
  · refine ⟨0,0,0,0,0, by omega, by omega, by omega, by omega, by omega, ?_⟩
    interval_cases m <;> decide
  let q := m/3
  let k := (q-1).toNat
  have h : (k:ℤ) = q-1 := by unfold k q; omega
  have g : 1 ≤ q ∧ 3*q ≤ m ∧ m ≤ 3*q+2 := by unfold q; omega
  have b1 : 0 ≤ q ∧ q < m := by omega
  have b2 : 0 ≤ q+1 ∧ q+1 < m := by omega
  have b3 : (k:ℤ) < m := by omega
  rcases B_cases g.2.1 g.2.2 g.1 with r|r|r
  · refine ⟨q,q,q,q,k,b1,b1,b1,b1,b3,(sharp_bound b1 b1 b1 b1 b3).2.mpr ?_⟩
    rw [optimal,ite_eq_right h2]
    left
    simp [side,totals]
    omega
  · refine ⟨q,q,q,q+1,k,b1,b1,b1,b2,b3,(sharp_bound b1 b1 b1 b2 b3).2.mpr ?_⟩
    rw [optimal,ite_eq_right h2]
    left
    simp [side,totals]
    omega
  · refine ⟨q,q+1,q+1,q+1,k,b1,b2,b2,b2,b3,(sharp_bound b1 b2 b2 b2 b3).2.mpr ?_⟩
    rw [optimal,ite_eq_right h2]
    left
    simp [side,totals]
    omega

end Floors
