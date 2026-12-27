import UTRounds

/-! # Factorial ambiguity up to an exponential factor at every size -/

namespace TreeD
variable {a m n r : ℕ}

theorem halving (hr : r ≤ 1) :
    (2*m+r).factorial * 2^m * 16^m ≤ m.factorial^2 * 16^(2*m+r) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2*m+r)
  rw [show 2*m+r-m=m+r by omega] at h1
  have h2 : (m+r).factorial ≤ 2^m * m.factorial := by
    refine (Nat.factorial_le (show m+r ≤ m+1 by omega)).trans ?_
    rw [Nat.factorial_succ]
    apply Nat.mul_le_mul_right
    exact Nat.lt_two_pow_self
  have h3 : (2*m+r).factorial ≤ 2^(2*m+r) * m.factorial * (2^m * m.factorial) :=
    h1 ▸ Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)) h2
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)).trans ?_
  have he : 2^(2*m+r) * m.factorial * (2^m * m.factorial) * 2^m * 16^m =
      m.factorial^2 * 16^(2*m) * 2^r := by
    have h4 : (2:ℕ)^(4*m) = 16^m := by rw [pow_mul];rfl
    rw [pow_add,show (16:ℕ)^(2*m) = 16^m*16^m by rw [two_mul,pow_add],← h4]
    ring
  rw [he,pow_add,mul_assoc (m.factorial^2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem many_blocks (ha : 1 < a) (hn : 0 < n) : ∃ T, Builds a n T ∧
    n.factorial^2 ≤ weight (stack a n) T * 16^n := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : n=1
    · subst n
      exact ⟨[],⟨rfl,trivial,by simp [endStock],by simp⟩,by simp [weight]⟩
    obtain ⟨m,r,hm,hr,rfl⟩ : ∃ m r, 0 < m ∧ r ≤ 1 ∧ n = 2*m+r :=
      ⟨n/2,n%2,by omega,by omega,by omega⟩
    obtain ⟨U,hu,hw⟩ := ih m (by omega) (by omega : 1 < a+a) hm
    obtain ⟨T,ht,_,hc⟩ := combine (by omega : 0 < a) hm hr hu
    refine ⟨T,ht,?_⟩
    let v := weight (stack a (2*m+r)) T
    let w := weight (stack (a+a) m) U
    let f := (2*m+r).factorial
    have hz : 0 < 2^m * (16:ℕ)^m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    apply (Nat.mul_le_mul_right_iff hz).mp
    calc
      _ = f * (f * 2^m * 16^m) := by unfold f;ring
      _ ≤ f * (m.factorial^2 * 16^(2*m+r)) := Nat.mul_le_mul_left _ (halving hr)
      _ ≤ f * (w * 16^m * 16^(2*m+r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)
      _ = (f*w) * (16^m * 16^(2*m+r)) := by ring
      _ ≤ (v*2^m) * (16^m * 16^(2*m+r)) := Nat.mul_le_mul_right _ (hc ha)
      _ = _ := by unfold v;ring

theorem lower (hn : 1 < n) : ∃ x : Ranked n, n.factorial ≤ ambiguity x * 16^n := by
  obtain ⟨m,r,hm,hr,rfl⟩ : ∃ m r, 0 < m ∧ r ≤ 1 ∧ n = 2*m+r :=
    ⟨n/2,n%2,by omega,by omega,by omega⟩
  obtain ⟨U,hu,hw⟩ := many_blocks (by decide : 1 < 1+1) hm
  obtain ⟨T,ht,hc,_⟩ := combine (by decide : 0 < 1) hm hr hu
  have he : stack 1 (2*m+r) = blank := by funext; simp [stack,blank]
  rw [he] at hc
  unfold Builds at ht
  rw [he,one_mul] at ht
  obtain ⟨D,hD⟩ := realization ht
  let x : Ranked (2*m+r) := ⟨T,D,ht,hD⟩
  refine ⟨x,?_⟩
  rw [formula]
  change _ ≤ weight blank T * _
  have hz : 0 < (16:ℕ)^m := Nat.pow_pos (by decide)
  apply (Nat.mul_le_mul_right_iff hz).mp
  calc
    _ ≤ (2*m+r).factorial * 2^m * 16^m :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ m.factorial^2 * 16^(2*m+r) := halving hr
    _ ≤ weight blank T * 16^m * 16^(2*m+r) :=
      Nat.mul_le_mul_right _ (hw.trans (Nat.mul_le_mul_right _ hc))
    _ = _ := by ring

end TreeD
