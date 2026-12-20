import Classical

namespace Lamont

variable {b n q r a w : ℕ}

/-- When both digits miss the maximum, the next number has
trailing digit equal to the product of the two deficits. -/
theorem corner (ha : 1 < a) (hqa : a ≤ q) (hra : a ≤ r)
    (hqb : q ≤ b) (hrb : r ≤ b)
    (hp : a ≤ height b (q*b+r)) (hd : (b-q)*(b-r)+1 < a) :
    q = b ∨ r = b := by
  by_contra! hc
  obtain ⟨h,d,hhe,hde⟩ : ∃ h d, h+q=b ∧ d+r=b :=
    ⟨b-q,b-r,by omega,by omega⟩
  rw [show b-q=h by omega, show b-r=d by omega] at hd
  have hh : 0 < h := by omega
  have hpd : 0 < d := by omega
  have hlt : d < q := by nlinarith
  have he : q*r = (q-d)*b + h*d := by
    nlinarith [congrArg (·*b) (Nat.sub_add_cancel hlt.le),
      congrArg (·*d) hhe,congrArg (q*·) hde]
  rw [two_step (by omega) hqb (by omega) hrb,he] at hp
  have := trailing (by omega : 0 < q-d) (by omega : q-d ≤ b)
    (Nat.mul_pos hh hpd) (by omega)
  omega

theorem gap_ratio (hb : 0 < b) (ha : 1 < a) (hp : a ≤ height b n) :
    a*(a-1) ≤ product b n ∧ product b n ≤ b*(n-product b n) := by
  have hn : b < n := by by_contra! hc; rw [small hc] at hp; omega
  rw [step hb hn] at hp
  have hl := relative_drop hb hn
  have hd := product_drop hb hn
  constructor
  · have h := threshold (by omega : a-1 ≤ height b (product b n)) hb
    rw [Nat.sub_add_cancel (by omega),Nat.mul_comm] at h
    exact h
  · nlinarith [congrArg (b*·) (Nat.sub_add_cancel (by omega : product b n ≤ n))]

theorem short_word (hb : 0 < b) (ha : 4*(w+1)^3 ≤ a) (hp : a ≤ height b n)
    (hn : n ≤ a*(a+w)) : n ≤ b*(b+1) := by
  have hw : 1 ≤ (w+1)^3 := Nat.one_le_pow _ _ (by omega)
  have h : 1 < a := by omega
  by_contra! hc
  have hy := (gap_ratio hb h hp).1
  have hd : n-product b n ≤ a*(w+1) := by
    have : a*(a-1)+a=a*a := by nlinarith [congrArg (a*·) (Nat.sub_add_cancel (by omega : 1 ≤ a))]
    rw [Nat.mul_add] at hn ⊢
    omega
  have hu : (a*(a-1))^2 ≤ (a*(w+1))^3 :=
    (Nat.pow_le_pow_left hy 2).trans ((cubic_drop hb hc).trans (Nat.pow_le_pow_left hd 3))
  have hs : (a-1)^2 ≤ a*(w+1)^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by nlinarith)
    nlinarith
  have h' := Nat.sub_add_cancel (show 1 ≤ a by omega)
  nlinarith [Nat.mul_le_mul_left a ha,congrArg (·^2) h',congrArg (a*·) h']

/-- Exactly two possibilities in a growing window. -/
def edge (a b n : ℕ) :=
  (∃ u, a ≤ u ∧ u ≤ b ∧ n = (u+1)*b) ∨
  (∃ v, a ≤ v ∧ v ≤ b ∧ n = b*b+v)

theorem edge_high (ha : 0 < a) (he : edge a b n) : a ≤ height b n := by
  rcases he with ⟨u,hu,hub,rfl⟩ | ⟨v,hv,hvb,rfl⟩
  · rw [multiple (by omega) hub]; omega
  · rw [full_left (by omega) hvb]; omega

theorem edge_necessary (ha : 1 < a) (hb : 0 < b)
    (hp : a ≤ height b n) (hs : n ≤ b*(b+1))
    (hw : b ≤ a+w) (hd : w^2+1 < a) : edge a b n := by
  have hl : b < n := by by_contra! hc; rw [small hc] at hp; omega
  obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (show 0 < n by omega)
  have hqb : q ≤ b := by by_contra! hc; nlinarith
  have hqa := hp.trans (leading hqb hr hrb)
  have hra := hp.trans (trailing (by omega) hqb hr hrb)
  have hdd : (b-q)*(b-r) ≤ w^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  rcases corner ha hqa hra hqb hrb hp (by omega) with he|he
  · exact Or.inr ⟨r,hra,hrb,by rw [he]⟩
  · exact Or.inl ⟨q,hqa,hqb,by rw [he]; ring⟩

theorem window (hb : 0 < b) (ha : 4*(w+1)^3 ≤ a)
    (hn : n ≤ a*(a+w)) : a ≤ height b n ↔ edge a b n := by
  have hw : 1 ≤ (w+1)^3 := Nat.one_le_pow _ _ (by omega)
  have ha' : 1 < a := by omega
  refine ⟨fun hp => ?_,edge_high (by omega)⟩
  have hs := short_word hb ha hp hn
  have hl : b < n := by by_contra! hc; rw [small hc] at hp; omega
  obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (show 0 < n by omega)
  have hqb : q ≤ b := by by_contra! hc; nlinarith
  have hqa := hp.trans (leading hqb hr hrb)
  exact edge_necessary ha' hb hp hs (by nlinarith : b ≤ a+w) (by nlinarith)

theorem absolute_window (ha : 4*(w+1)^3 ≤ a)
    (hn : n ≤ a*(a+w)) : a ≤ absolute n ↔ ∃ b, edge a b n := by
  have hw : 1 ≤ (w+1)^3 := Nat.one_le_pow _ _ (by omega)
  constructor
  · intro hp
    have hn' : 0 < n := by nlinarith [absolute_bound n]
    obtain ⟨b,hb,_,he⟩ := maximizing hn'
    rw [he] at hp
    exact ⟨b,(window hb ha hn).mp hp⟩
  · rintro ⟨b,he⟩
    exact (edge_high (by omega) he).trans (dominated ..)

end Lamont
