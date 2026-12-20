import URT.Rows

namespace URT.Layout
variable {n : Nat} (g : Layout n)

theorem residue_small (t q a b : Nat) (hn : 6 ≤ n) (hq : q ≤ 5) (ha : a ≤ 1) (hb : b ≤ 1)
    (e : (t+a)%(n+1) = (t+n*q+b)%(n+1)) : a+q=b := by
  have f : (t+a+q)%(n+1)=(t+b)%(n+1) := by
    rw [← Nat.mod_add_mod,e,Nat.mod_add_mod,
      show t+n*q+b+q=t+b+(n+1)*q by rw [Nat.succ_mul]; omega,Nat.add_mul_mod_self_left]
  by_cases l : b<a+q
  · obtain ⟨s,hs,eq⟩ := from_same f.symm (by omega)
    have := Nat.mul_le_mul_left (n+1) (show 1 ≤ s by omega)
    omega
  by_cases u : a+q<b
  · obtain ⟨s,hs,eq⟩ := from_same f (by omega)
    have := Nat.mul_le_mul_left (n+1) (show 1 ≤ s by omega)
    omega
  omega

theorem no_cross {x p : Nat} (hp : 0 < p) (short : p ≤ 5*g.A+5)
    (fixed : 2*(n+1) ≤ g.word x) (e : g.word x = g.word (x+p))
    (nearby : g.word (x-1) = g.word (x+p+1) ∨ g.word (x+1) = g.word (x+p-1)) : False := by
  obtain ⟨t,q,b,hq,eq,i,k,j⟩ := g.anchored hp fixed e
  have hn := g.hn
  have small : q ≤ 5 := by
    apply Nat.le_of_not_lt
    intro bad
    have := Nat.mul_le_mul_left g.A (show 6 ≤ q by omega)
    have := g.pos
    omega
  rcases k with rfl|⟨rfl,extra⟩
  · have no : t%(n+1) ≠ (t+n*q)%(n+1) := by
      intro a
      have := residue_small t q 0 0 hn small (by decide) (by decide) a
      omega
    rw [show x-1=g.start t by omega,show x+p+1=g.start (t+n*q)+2 by omega,
        show x+1=g.start t+2 by omega,show x+p-1=g.start (t+n*q) by omega,
        g.X,g.Y,g.Y,g.X,g.active_eq,g.active_eq] at nearby
    exact nearby.elim (fun l => no l.1) (fun l => no l.1)
  · have extra' : g.late (t+n*q) := by
      unfold late; rw [Nat.add_mul_mod_self_left]; exact extra
    have f := g.step t
    have h := g.step (t+n*q)
    rw [ite_eq_left extra] at f
    rw [ite_eq_left extra'] at h
    rw [show x-1=g.start t+2 by omega,show x+p+1=g.start (t+n*q+1) by omega,
        show x+1=g.start (t+1) by omega,show x+p-1=g.start (t+n*q)+2 by omega,
        g.Y,g.X,g.X,g.Y,g.active_eq,g.active_eq] at nearby
    rcases nearby with l|r
    · have one : q=1 := by have := residue_small t q 0 1 hn small (by decide) (by decide) l.1; omega
      rw [one,Nat.mul_one, Nat.add_assoc t n 1] at l
      have le : t%n+1 < n := by unfold late Layout.extra at extra; omega
      rw [← (g.step_turn t le).mpr extra] at l
      omega
    · have := residue_small t q 1 0 hn small (by decide) (by decide) r.1
      omega

theorem reverse_pair {i p : Nat} (hp : 2 ≤ p) (short : p ≤ 5*g.A+4)
    (e : g.word i = g.word (i+p+1)) (f : g.word (i+1) = g.word (i+p)) : False := by
  by_cases a : 2*(n+1) ≤ g.word i
  · apply g.no_cross (p:=p+1) (by omega) (by omega) a (by rwa [← Nat.add_assoc])
    right
    rwa [show i+(p+1)-1=i+p by omega]
  by_cases b : 2*(n+1) ≤ g.word (i+1)
  · have t : i+1+(p-1) = i+p := by omega
    apply g.no_cross (p:=p-1) (by omega) (by omega) b (by rwa [t])
    left
    rwa [t,Nat.add_sub_cancel]
  exact g.no_back_aa (Nat.lt_of_not_ge a) (Nat.lt_of_not_ge b) e f


theorem consecutive (i : Nat) :
    ∃ t j k, j < k ∧ k < 6 ∧ i+j=g.start t+2 ∧ i+k=g.start (t+1) := by
  obtain ⟨t,c⟩ := g.cases_at i
  have b := g.bounds t
  by_cases h : i ≤ g.start t+2
  · exact ⟨t,g.start t+2-i,g.start (t+1)-i,by omega,by omega,by omega,by omega⟩
  have := g.bounds (t+1)
  exact ⟨t+1,g.start (t+1)+2-i,g.start (t+1+1)-i,by omega,by omega,by omega,by omega⟩

theorem no_long_rev {i p r : Nat} (hr : 6 ≤ r) (h : Rev g.word i p r) : False := by
  obtain ⟨t,j,k,lt,small,l,x⟩ := g.consecutive i
  have e := h j (by omega)
  have f := h k (by omega)
  rw [l,g.Y] at e
  rw [x,g.X] at f
  obtain ⟨v,b,hb,eb,cb⟩ := g.describe (show g.word (i+p+(r-1-j))<2*(n+1) by
    rw [← e]; exact g.active_lt ..)
  obtain ⟨u,c,hc,ec,cc⟩ := g.describe (show g.word (i+p+(r-1-k))<2*(n+1) by
    rw [← f]; exact g.active_lt ..)
  have a := ((g.active_eq ..).mp (e.trans cb)).1
  have d := ((g.active_eq ..).mp (f.trans cc)).1
  apply backward_close a d _ _ g.hn
  · apply Nat.le_of_not_lt
    intro h'
    have := g.near h'
    omega
  · apply Nat.le_of_not_lt
    intro h'
    have := g.mono (show u+4 ≤ v by omega)
    have := g.gap u 4
    omega

theorem backward {i p r : Nat} (hr : 0 < r) (hp : r ≤ p)
    (h : Rev g.word i p r) : g.A*r ≤ p := by
  by_cases one : r=1
  · subst r
    rw [Nat.mul_one]
    exact g.letter_gap (by omega) (h 0 hr)
  by_cases large : 6 ≤ r
  · exact False.elim (g.no_long_rev large h)
  apply Nat.le_of_not_lt
  intro bad
  have le := Nat.mul_le_mul_left g.A (show r ≤ 5 by omega)
  have e := h 0 hr
  have f := h 1 (by omega)
  apply g.reverse_pair (i:=i) (p:=p+(r-2)) (by omega) (by omega)
  · rwa [show i+(p+(r-2))+1 = i+p+(r-1-0) by omega]
  · rwa [show i+(p+(r-2)) = i+p+(r-1-1) by omega]

end URT.Layout
