import Rigidity

namespace Lamont

variable {b n a : ℕ}

/-- Each step for which at least b+1 steps remain costs at least b(b+1). -/
theorem deep_chain (hb : 0 < b) (t : ℕ) (hp : b+t ≤ height b n) :
    (t+1)*(b*(b+1)) ≤ n := by
  induction t generalizing n with
  | zero => simpa using threshold hp hb
  | succ t ih =>
    have hl := threshold hp hb
    have h : b*(b+1) < n := by nlinarith
    rw [step hb (by nlinarith)] at hp
    obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (by omega : 0 < n)
    have hq : b < q := by by_contra! hc; nlinarith
    exact (show (t+1+1)*(b*(b+1)) ≤ product b (q*b+r)+b*(b+1) by
      nlinarith [ih (by omega : b+t ≤ height b (product b (q*b+r)))]).trans
        (deep_drop hq hr hrb)

set_option maxHeartbeats 3000000 in
theorem small_bases : ∀ i : Fin 4, ∀ j : Fin 506,
    j.val < 42 ∨ (height (i.val+2) j.val+1)*(height (i.val+2) j.val+2) ≤ j.val := by
  decide +kernel

theorem record_short (hb : 0 < b) (ha : 6 ≤ a)
    (hp : a ≤ height b n) (hn : n < (a+1)*(a+2)) : n ≤ b*(b+1) := by
  by_contra! hc
  have hna := threshold hp hb
  have h42 : 42 ≤ n := by nlinarith
  by_cases hb1 : b = 1
  · subst b
    rw [unary (by omega)] at hp
    omega
  obtain ⟨hy,hd⟩ := gap_ratio hb (by omega) hp
  have hg : n-product b n ≤ 4*a+1 := by
    have : a*(a-1)+a=a*a := by nlinarith [congrArg (a*·) (Nat.sub_add_cancel (by omega : 1 ≤ a))]
    have : n ≤ a*(a-1) + (4*a+1) := by nlinarith
    omega
  have hab : a ≤ 4*b+1 := by
    by_contra! h
    nlinarith [congrArg (a*·) (Nat.sub_add_cancel (by omega : 1 ≤ a)),
      Nat.mul_le_mul_left b hg]
  by_cases h6 : b < 6
  · have hn' : n < 506 := by nlinarith
    have h := small_bases ⟨b-2,by omega⟩ ⟨n,hn'⟩
    change n < 42 ∨ (height (b-2+2) n+1)*(height (b-2+2) n+2) ≤ n at h
    rw [Nat.sub_add_cancel (by omega)] at h
    nlinarith [h.resolve_left (by omega)]
  have hdeep : b < a := by
    by_contra! h
    obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (by omega : 0 < n)
    have hq : b < q := by by_contra! hl; nlinarith
    have := deep_drop hq hr hrb
    have : b*(b+1) ≤ 4*a+1 := by omega
    nlinarith
  let t := a-b
  have ht : 0 < t := by unfold t; omega
  have he : a=b+t := by unfold t; omega
  have ht' : t ≤ 3*b+1 := by omega
  have hl := deep_chain hb t (by omega : b+t ≤ height b n)
  rw [he] at hn
  by_cases h1 : t = 1
  · rw [h1] at hn hl
    nlinarith
  have hk : b+1 ≤ b*b-b-t-3 := by
    have : b+1+(b+t+3) ≤ b*b := by nlinarith
    omega
  have hk' : b+1+(b+t+3) ≤ b*b := by omega
  nlinarith [Nat.mul_le_mul_left t hk', Nat.mul_le_mul_right (b+1) (show 2 ≤ t by omega)]

theorem record_base (hb : 0 < b) (ha : 6 ≤ a) (hn : n < (a+1)*(a+2)) :
    a ≤ height b n ↔ edge a b n := by
  refine ⟨fun hp => ?_,edge_high (by omega)⟩
  have hs := record_short hb ha hp hn
  have hl : b < n := by by_contra! hc; rw [small hc] at hp; omega
  obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (by omega : 0 < n)
  have hqb : q ≤ b := by by_contra! hc; nlinarith
  have hqa := hp.trans (leading hqb hr hrb)
  have hra := hp.trans (trailing (by omega) hqb hr hrb)
  have hw : b ≤ a+2 := by by_contra! hc; nlinarith
  exact edge_necessary (by omega) hb hp hs hw (by omega)

theorem three_points (ha : 6 ≤ a) (hn : n < (a+1)*(a+2)) :
    absolute n = a ↔ n = a*(a+1) ∨ n = (a+1)^2 ∨ n = (a+1)*(a+2)-1 := by
  constructor
  · intro hp
    have h := absolute_bound n
    rw [hp] at h
    obtain ⟨b,hb,_,he⟩ := maximizing (show 0 < n by nlinarith)
    have hh := (record_base hb ha hn).mp (by omega)
    rcases hh with ⟨u,hu,hub,rfl⟩|⟨v,hv,hvb,rfl⟩
    · have hl : b ≤ a+1 := by by_contra! hc; nlinarith
      have he' : u = a := by
        by_contra hc
        have hh : a+1 ≤ u := by omega
        nlinarith
      rcases (by omega : b=a ∨ b=a+1) with h'|h'
      · left; rw [he',h']; ring
      · right; left; rw [he',h']; ring
    · have hl : b ≤ a+1 := by by_contra! hc; nlinarith
      rcases (by omega : b=a ∨ b=a+1) with h'|h'
      · left; have hv' : v=a := by omega
        rw [hv',h']; ring
      · right; right
        have hv' : v=a := by
          by_contra hc
          have hh : a+1 ≤ v := by omega
          nlinarith
        rw [hv',h']
        have he' : (a+1)*(a+1)+a+1=(a+1)*(a+2) := by ring
        omega
  · intro h
    have hl : absolute n ≤ a := by nlinarith [absolute_bound n]
    suffices a ≤ absolute n by omega
    rcases h with h|h|h
    · rw [h,optimum (by omega)]
    · have he : edge a (a+1) n := Or.inl ⟨a,le_rfl,by omega,by rw [h]; ring⟩
      exact (edge_high (by omega) he).trans (dominated ..)
    · have he : edge a (a+1) n := Or.inr ⟨a,le_rfl,by omega,by
        have he' : (a+1)*(a+1)+a+1=(a+1)*(a+2) := by ring
        omega⟩
      exact (edge_high (by omega) he).trans (dominated ..)

end Lamont
