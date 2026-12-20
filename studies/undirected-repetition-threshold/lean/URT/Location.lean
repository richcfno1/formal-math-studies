import URT.Letters

namespace URT.Layout
variable {n : Nat} (g : Layout n)

theorem from_same {t s p : Nat} (eq : t%p = s%p) (h : t < s) :
    ∃ q, 0 < q ∧ s = t+p*q := by
  have ht := Nat.mod_add_div t p
  have hs := Nat.mod_add_div s p
  have lt : t/p < s/p := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_left p bad
    omega
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨q,by omega,?_⟩
  rw [hq,Nat.mul_add] at hs
  omega

theorem anchored {i p : Nat} (hp : 0 < p) (fixed : 2*(n+1) ≤ g.word i)
    (e : g.word i = g.word (i+p)) :
    ∃ t q b, 0 < q ∧ p = g.A*q ∧ i = g.start t+b ∧
      (b=1 ∨ (b=3 ∧ g.late t)) ∧ i+p = g.start (t+n*q)+b := by
  have hn := g.hn
  obtain ⟨t,h⟩ := g.fixed fixed
  obtain ⟨s,k⟩ := g.fixed (show 2*(n+1) ≤ g.word (i+p) by rw [← e]; exact fixed)
  have a := Nat.mod_lt t (show 0<n by omega)
  have b := Nat.mod_lt s (show 0<n by omega)
  have up (z : Nat) (hi : i=g.start t+z) (hj : i+p=g.start s+z)
      (rem : t%n=s%n) : ∃ q, 0<q ∧ s=t+n*q ∧ p=g.A*q := by
    have lt : t < s := by
      apply Nat.lt_of_not_ge
      intro l
      have := g.mono l
      omega
    obtain ⟨q,hq,rfl⟩ := from_same rem lt
    have := g.cycle t q
    exact ⟨q,hq,rfl,by omega⟩
  rcases h with h|⟨h,ht⟩ <;> rcases k with k|⟨k,hk⟩
  · rw [k,g.F,h,g.F,anchor,anchor] at e
    obtain ⟨q,hq,rfl,hp⟩ := up 1 h k (by omega)
    exact ⟨t,q,1,hq,hp,h,.inl rfl,k⟩
  · rw [k,g.G _ hk,h,g.F,anchor,tail] at e; omega
  · rw [k,g.F,h,g.G _ ht,anchor,tail] at e; omega
  · rw [k,g.G _ hk,h,g.G _ ht,tail,tail] at e
    have same : t%n=s%n := by
      unfold late extra at ht hk
      split at e <;> split at e <;> omega
    obtain ⟨q,hq,rfl,hp⟩ := up 3 h k same
    exact ⟨t,q,3,hq,hp,h,.inr ⟨rfl,ht⟩,k⟩

theorem active_sep {t s b c : Nat} (hb : b ≤ 1) (hc : c ≤ 1)
    (lt : g.start t + 2*b < g.start s + 2*c)
    (e : g.active t b = g.active s c) :
    t+(n+1) ≤ s ∧ g.start t+2*b+g.A < g.start s+2*c := by
  obtain ⟨rem,eq⟩ := (g.active_eq ..).mp e
  have before : t < s := by
    apply Nat.lt_of_not_ge
    intro h
    by_cases same : s=t
    · subst s; omega
    have := g.near (show s<t by omega)
    omega
  obtain ⟨q,hq,es⟩ := from_same rem before
  have a := Nat.mul_le_mul_left (n+1) (show 1 ≤ q by omega)
  rw [Nat.mul_one] at a
  have le : t+(n+1) ≤ s := by omega
  have step := g.near (show t+n*1<s by omega)
  rw [g.cycle,Nat.mul_one] at step
  exact ⟨le,by omega⟩

theorem letter_gap {i p : Nat} (hp : 0 < p) (e : g.word i = g.word (i+p)) : g.A ≤ p := by
  by_cases f : 2*(n+1) ≤ g.word i
  · obtain ⟨_,q,_,hq,eq,_⟩ := g.anchored hp f e
    have := Nat.mul_le_mul_left g.A (show 1 ≤ q by omega)
    omega
  have a := Nat.lt_of_not_ge f
  obtain ⟨t,b,hb,ei,ew⟩ := g.describe a
  obtain ⟨s,c,hc,ej,fw⟩ := g.describe (show g.word (i+p)<2*(n+1) by rwa [← e])
  have := g.active_sep hb hc (show g.start t+2*b < g.start s+2*c by omega) (ew.symm.trans (e.trans fw))
  omega

end URT.Layout
