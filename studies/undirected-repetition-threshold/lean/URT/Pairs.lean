import URT.Location

namespace URT.Layout
variable {n : Nat} (g : Layout n)

theorem two_active {i : Nat} (h : g.word i < 2*(n+1))
    (h' : g.word (i+1) < 2*(n+1)) :
    ∃ t, i=g.start t+2 ∧ ¬g.late t ∧ i+1=g.start (t+1) := by
  obtain ⟨t,b,hb,e,_⟩ := g.describe h
  by_cases zero : b=0
  · rw [zero, Nat.mul_zero, Nat.add_zero] at e
    rw [e,g.F,anchor] at h'; omega
  have a : i = g.start t+2 := by omega
  have l : ¬ g.late t := by
    intro late
    rw [show i+1=g.start t+3 by omega,g.G _ late,tail] at h'; omega
  exact ⟨t,a,l,by rw [g.step,ite_eq_right l]; omega⟩

theorem pair_flip {t : Nat} (ht : ¬ g.late t)
    (left : g.turn t = g.turn (t+(n+1))) :
    g.turn (t+1) ≠ g.turn (t+1+(n+1)) := by
  have hn := g.hn
  have a : (t+1)%n=0 := by
    rcases g.next_res t with h|h
    · exact False.elim (ht ((g.step_turn _ h.2.2).mp left))
    · exact h.1
  rw [Ne,g.step_turn (t+1) (by omega)]
  unfold late extra
  omega

theorem aa_gap {i p : Nat} (hp : 0 < p) (a : g.word i < 2*(n+1))
    (b : g.word (i+1) < 2*(n+1)) (h : g.word i = g.word (i+p))
    (k : g.word (i+1) = g.word (i+p+1)) : g.A*2 ≤ p := by
  obtain ⟨t,e,l,f⟩ := g.two_active a b
  obtain ⟨s,x,_,y⟩ := g.two_active (show g.word (i+p)<2*(n+1) by rwa [← h])
    (show g.word (i+p+1)<2*(n+1) by rwa [← k])
  rw [x,e,g.Y,g.Y,g.active_eq] at h
  rw [y,f,g.X,g.X,g.active_eq] at k
  have lt : t<s := by
    apply Nat.lt_of_not_ge; intro bad; have := g.mono bad; omega
  obtain ⟨q,hq,rfl⟩ := from_same h.1 lt
  by_cases one : q=1
  · rw [one,Nat.mul_one] at h k
    rw [show t+(n+1)+1=t+1+(n+1) by omega] at k
    have ht : g.turn t < 2 := by unfold turn; omega
    have hu : g.turn (t+(n+1)) < 2 := by unfold turn; omega
    have hx : g.turn (t+1) < 2 := by unfold turn; omega
    have hv : g.turn (t+1+(n+1)) < 2 := by unfold turn; omega
    exact False.elim ((g.pair_flip l (by omega)) (by omega))
  have le := Nat.mul_le_mul_left (n+1) (show 2 ≤ q by omega)
  have m := g.mono (show t+n*2 ≤ t+(n+1)*q by omega)
  rw [g.cycle] at m
  omega

theorem not_next (t : Nat) (h : 6 ≤ n) : t%(n+1) ≠ (t+1)%(n+1) := by
  intro e
  obtain ⟨q,hq,eq⟩ := from_same e (by omega)
  have := Nat.mul_le_mul_left (n+1) (show 1 ≤ q by omega)
  omega

theorem backward_close {t u v : Nat}
    (eq : t%(n+1)=v%(n+1)) (eq' : (t+1)%(n+1)=u%(n+1))
    (h : u ≤ v) (le : v ≤ u+3) (hn : 6 ≤ n) : False := by
  have same : (v+1)%(n+1) = u%(n+1) := by
    rw [← Nat.mod_add_mod, ← eq, Nat.mod_add_mod,eq']
  obtain ⟨q,hq,he⟩ := from_same same.symm (by omega)
  have := Nat.mul_le_mul_left (n+1) (show 1 ≤ q by omega)
  omega

theorem no_back_aa {i y : Nat} (a : g.word i < 2*(n+1))
    (b : g.word (i+1) < 2*(n+1)) (h : g.word i = g.word (y+1))
    (k : g.word (i+1) = g.word y) : False := by
  obtain ⟨t,e,_,f⟩ := g.two_active a b
  obtain ⟨s,x,_,z⟩ := g.two_active (show g.word y<2*(n+1) by rwa [← k])
    (show g.word (y+1)<2*(n+1) by rwa [← h])
  rw [z,e,g.X,g.Y,g.active_eq] at h
  rw [x,f,g.Y,g.X,g.active_eq] at k
  exact backward_close h.1 k.1 (by omega) (by omega) g.hn

end URT.Layout
