import URT.Pairs

namespace URT.Layout
variable {n : Nat} (g : Layout n)

theorem other {i : Nat} (fixed : 2*(n+1) ≤ g.word i) : g.word (i+1) < 2*(n+1) := by
  obtain ⟨t,h|⟨h,late⟩⟩ := g.fixed fixed
  · rw [show i+1=g.start t+2 by omega,g.Y]; exact g.active_lt .. 
  · have b := g.step t
    rw [ite_eq_left late] at b
    rw [show i+1=g.start (t+1) by omega,g.X]; exact g.active_lt ..

theorem two_have (i : Nat) : ∃ j, j<2 ∧ g.word (i+j)<2*(n+1) := by
  by_cases h : 2*(n+1) ≤ g.word i
  · exact ⟨1,by decide,g.other h⟩
  · exact ⟨0,by decide,Nat.lt_of_not_ge h⟩

theorem three_have (i : Nat) : ∃ j, j<3 ∧ 2*(n+1) ≤ g.word (i+j) := by
  by_cases h : 2*(n+1) ≤ g.word i
  · exact ⟨0,by decide,h⟩
  by_cases k : 2*(n+1) ≤ g.word (i+1)
  · exact ⟨1,by decide,k⟩
  obtain ⟨t,_,_,e⟩ := g.two_active (Nat.lt_of_not_ge h) (Nat.lt_of_not_ge k)
  refine ⟨2,by decide,?_⟩
  rw [show i+2=g.start (t+1)+1 by omega,g.F,anchor]
  omega

theorem active_slot (t b : Nat) (hb : b ≤ 1) :
    g.word (g.start t+2*b) = g.active t b := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact g.X _
  · exact g.Y _

theorem same_row (t b q : Nat) (hb : b ≤ 1)
    (eq : g.word (g.start t+2*b) = g.word (g.start t+2*b+g.A*q)) :
    t%(n+1)=(t+n*q)%(n+1) ∧ g.turn t = g.turn (t+n*q) := by
  rw [show g.start t+2*b+g.A*q=g.start (t+n*q)+2*b by rw [g.cycle]; omega,
    g.active_slot _ _ hb,g.active_slot _ _ hb,g.active_eq] at eq
  have h : g.turn t<2 := by unfold turn; omega
  have k : g.turn (t+n*q)<2 := by unfold turn; omega
  exact ⟨eq.1,by omega⟩

theorem distance {i p r : Nat} (hr : 2 ≤ r) (hp : 0 < p)
    (h : Fwd g.word i p r) (fixed : ∃ j, j<r ∧ 2*(n+1)≤g.word (i+j)) :
    ∃ s, 0 < s ∧ p = g.A*((n+1)*s) := by
  obtain ⟨j,hj,f⟩ := fixed
  have e := h j hj
  rw [Nat.add_right_comm i p j] at e
  obtain ⟨_,q,_,hq,rfl,_⟩ := g.anchored hp f e
  obtain ⟨k,hk,hf⟩ := g.two_have i
  obtain ⟨t,b,hb,ek,_⟩ := g.describe hf
  have cmp := h k (by omega)
  rw [Nat.add_right_comm i _ k,ek] at cmp
  have hn := g.hn
  have lt := Nat.mul_pos (show 0<n by omega) hq
  obtain ⟨u,_,hu⟩ := from_same (g.same_row t b q hb cmp).1 (by omega)
  have dv : n+1 ∣ n*q := ⟨u,by omega⟩
  have dq := Nat.dvd_sub (Nat.dvd_mul_right (n+1) q) dv
  rw [Nat.succ_mul, Nat.add_sub_cancel_left] at dq
  obtain ⟨s,rfl⟩ := dq
  exact ⟨s,Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at hq; omega),rfl⟩

/-- Worst placement of an interval is immediately after the Y position
of a group. The two initial offsets need no preceding group. -/
theorem coverage (i s : Nat) (hs : 0 < s) :
    ∃ t, ∀ j, j<span n s → ∃ b, b ≤ 1 ∧ i ≤ g.start (t+j)+2*b ∧
      g.start (t+j)+2*b ≤ i+(n+1)*s := by
  have each (t : Nat) (lo : i ≤ g.start t+2)
      (hi : g.start t ≤ i+(n+1)*s) :
      ∃ b, b ≤ 1 ∧ i ≤ g.start t+2*b ∧ g.start t+2*b ≤ i+(n+1)*s := by
    by_cases x : i ≤ g.start t
    · exact ⟨0,by decide,by omega,by omega⟩
    have := Nat.mul_le_mul_left (n+1) (show 1 ≤ s by omega)
    have hn := g.hn
    exact ⟨1,by decide,by omega,by omega⟩
  obtain ⟨t,h⟩ := g.cases_at i
  have b := g.span_bound t s hs
  by_cases a : i ≤ g.start t+2
  · refine ⟨t,?_⟩
    intro j hj
    have := g.mono (show t ≤ t+j by omega)
    have := g.near (show t+j<t+span n s by omega)
    exact each _ (by omega) (by omega)
  · refine ⟨t+1,?_⟩
    intro j hj
    have := g.mono (show t+1 ≤ t+1+j by omega)
    have := g.bounds t
    have := g.mono (show t+1+j≤t+span n s by omega)
    exact each _ (by omega) (by omega)

end URT.Layout
