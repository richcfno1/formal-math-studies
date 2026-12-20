import Descent

namespace Lamont

variable {b n a : ℕ}

theorem envelope (hb : 0 < b) (n : ℕ) :
    height b n * (height b n + 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : n ≤ b
    · simp [small hl]
    by_cases hu : b = 1
    · subst b
      rw [unary (by omega)]
      omega
    by_cases hd : b*(b+1) < n
    · have hy := product_drop hb (show b < n by omega)
      have hg := large_gap (by omega) hd _ (ih (product b n) (by omega))
      rw [step hb (by omega)]
      nlinarith [ih (product b n) (by omega)]
    obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (by omega : 0 < n)
    have hqb : q ≤ b := by by_contra! hc; nlinarith
    have hq : 0 < q := by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at hl; omega
    have h₁ := leading hqb hr hrb
    have h₂ := trailing hq hqb hr hrb
    nlinarith

theorem absolute_bound (n : ℕ) : absolute n * (absolute n+1) ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [absolute,small]
  obtain ⟨b,hb,_,he⟩ := maximizing (Nat.pos_of_ne_zero hn)
  rw [he]
  exact envelope hb n

theorem threshold (h : a ≤ height b n) (hb : 0 < b) : a*(a+1) ≤ n := by
  nlinarith [envelope hb n]

theorem attained (ha : 0 < a) : height a (a*(a+1)) = a := by
  rw [Nat.mul_comm,multiple ha le_rfl]

theorem optimum (ha : 0 < a) : absolute (a*(a+1)) = a := by
  have h := dominated a (a*(a+1))
  rw [attained ha] at h
  nlinarith [absolute_bound (a*(a+1))]

theorem minimum (ha : 0 < a) :
    IsLeast {n : ℕ | 0 < n ∧ absolute n = a} (a*(a+1)) := by
  refine ⟨⟨by nlinarith,optimum ha⟩,?_⟩
  intro n hn
  change 0 < n ∧ absolute n = a at hn
  rw [← hn.2]
  exact absolute_bound n

theorem unbounded (t : ℕ) : ∃ n, 0 < n ∧ t < absolute n := by
  refine ⟨(t+1)*(t+1+1),Nat.mul_pos (by omega) (by omega),?_⟩
  rw [optimum (by omega)]
  omega

theorem conjecture7 :
    (∀ t, ∃ n, 0 < n ∧ t < absolute n) ∧
    ∀ a, 0 < a → IsLeast {n : ℕ | 0 < n ∧ absolute n = a} (a*(a+1)) ∧
      height a (a*(a+1)) = a :=
  ⟨unbounded,fun _ ha => ⟨minimum ha,attained ha⟩⟩

theorem unique_base (ha : 0 < a) (hb : 0 < b)
    (h : height b (a*(a+1)) = a) : b = a := by
  have hl : b < a*(a+1) := by
    by_contra! hc
    rw [small hc] at h
    omega
  obtain ⟨q,r,hr,hrb,he⟩ := split hb (show 0 < a*(a+1) by omega)
  by_cases hqb : q ≤ b
  · rw [he] at h
    have h₁ := leading hqb hr hrb
    have h₂ := trailing (by omega) hqb hr hrb
    nlinarith
  have hu : 2 ≤ b := by
    by_contra! hc
    have h1 : b = 1 := by omega
    subst b
    rw [unary hl] at h
    nlinarith
  have hd : b*(b+1) < a*(a+1) := by nlinarith
  have hy := product_drop hb hl
  have hg := deep_drop (by omega : b < q) hr hrb
  rw [← he] at hg
  have hr' := relative_drop hb hl
  have hy' := envelope hb (product b (a*(a+1)))
  rw [step hb hl] at h
  have hj : a*a ≤ product b (a*(a+1))+a := by nlinarith
  have ha' : a ≤ 2*b+1 := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul_left b hj]
  have hb' : b ≤ 3 := by nlinarith
  have hx : b < a := by nlinarith
  interval_cases b <;> interval_cases a <;> first | omega | revert hj; decide +kernel

theorem table39 : absolute 110 = 10 ∧ height 10 110 = 10 :=
  ⟨optimum (by decide : 0 < 10),attained (by decide : 0 < 10)⟩

end Lamont
