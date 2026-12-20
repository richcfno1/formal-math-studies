import Ends
namespace Borders

variable {n m i j d : Nat} {w v : Word}

def Double (w : Word) (i : Nat) := w i = w (i+1)

theorem no3 (h : Near w n) (hn : 3<n) (hi : i+2<n) :
    ¬(Double w i ∧ Double w (i+1)) := by
  rintro ⟨a,b⟩
  have e := h i 1 (by decide) (by omega) (by
    rintro (_|_|t) r
    · exact a
    · exact b
    · omega)
  omega

theorem double_exists (h : Near w n) (hn : 5<n) (hi : i+4<n) :
    ∃ t, i≤t ∧ t<i+4 ∧ Double w t := by
  by_contra e
  push Not at e
  have a (r : Nat) (f : r≤2) : w (i+r) = w (i+2+r) := by
    have b := e (i+r) (by omega) (by omega)
    have c := e (i+r+1) (by omega) (by omega)
    unfold Double at *
    rw [show i+r+1+1 = i+2+r by omega] at c
    exact (by decide : ∀ x y z : Bool, x ≠ y → y ≠ z → x=z) _ _ _ b c
  have := h i 2 (by decide) hi a
  omega

theorem noMiddle (h : Near w n) (hn : 7<n) (hi : 0<i) (hj : i+5<n)
    (f : Double w i) (g : Double w (i+3)) : False := by
  have a := no3 h (by omega) (i:=i-1) (by omega)
  have b := no3 h (by omega) (i:=i) (by omega)
  have c := no3 h (by omega) (i:=i+2) (by omega)
  have e := no3 h (by omega) (i:=i+3) (by omega)
  have t : Copy w (i-1) 3 := by
    unfold Double at *
    rw [Nat.sub_add_cancel hi] at a
    have abc : ∀ p q r s t u v : Bool, ¬(p=q ∧ q=r) → ¬(q=r ∧ r=s) →
        ¬(s=t ∧ t=u) → ¬(t=u ∧ u=v) → q=r → t=u →
        p=s ∧ q=t ∧ r=u ∧ s=v := by decide
    obtain ⟨ps,qt,ru,sv⟩ := abc _ _ _ _ _ _ _ a b c e f g
    rintro (_|_|_|_|j) l
    · rw [Nat.add_zero,Nat.add_zero,show i-1+3=i+2 by omega]
      exact ps
    · rw [Nat.sub_add_cancel hi,show i-1+3+1=i+3 by omega]
      exact qt
    · rw [show i-1+2=i+1 by omega,show i-1+3+2=i+4 by omega]
      exact ru
    · rw [show i-1+3=i+2 by omega]
      exact sv
    · omega
  have := h _ _ (by decide) (by omega) t
  omega

theorem separated (h : Near w n) (hn : 12≤n) (l : Long w n) (hj : i+4<n)
    (f : Double w i) (g : Double w (i+3)) : False := by
  obtain ⟨d,t,r⟩ := l
  obtain ⟨dp,_,p⟩ := mem_periods.mp t
  by_cases z : i=0
  · subst i
    have a (j : Nat) (b : j≤4) : w (d+j)=w j := by
      rw [Nat.add_comm]
      exact (p j (by omega)).symm
    apply noMiddle h (by omega) dp (by omega)
    · unfold Double at *
      rw [a 1 (by decide)]
      simpa using (a 0 (by decide)).trans f
    · unfold Double at *
      rw [a 3 (by decide),a 4 (by decide)]
      exact g
  by_cases q : i+5=n
  · have a (j : Nat) (b : j≤4) : w (i-d+j)=w (i+j) := by
      rw [p (i-d+j) (by omega),show i-d+j+d=i+j by omega]
    apply noMiddle h (i:=i-d) (by omega) (by omega) (by omega)
    · unfold Double at *
      rw [a 1 (by decide)]
      simpa using (a 0 (by decide)).trans f
    · unfold Double at *
      rw [a 3 (by decide),a 4 (by decide)]
      exact g
  exact noMiddle h (by omega) (by omega) (by omega) f g

theorem doubles {i j : Nat} (h : Near w n) (hn : 12≤n) (l : Long w n) (hi : i≤j) (hj : j+1<n)
    (f : Double w i) (g : Double w j) : i%2=j%2 := by
  by_cases t : j≤i+4
  · by_contra e
    rcases show j=i+1 ∨ j=i+3 by omega with rfl|rfl
    · exact no3 h (by omega) (by omega) ⟨f,g⟩
    · exact separated h hn l (by omega) f g
  obtain ⟨s,a,b,c⟩ := double_exists h (by omega) (i:=i+1) (by omega)
  exact (doubles h hn l (show i≤s by omega) (by omega) f c).trans
    (doubles h hn l (by omega) hj c g)
termination_by j-i
decreasing_by all_goals omega

def Aligned (w : Word) (n a : Nat) :=
  ∀ i, i+1<n → (i+a)%2=0 → w i ≠ w (i+1)

theorem alignment (h : Near w n) (hn : 12≤n) (l : Long w n) :
    ∃ a ≤ 1, Aligned w n a := by
  obtain ⟨t,_,r,u⟩ := double_exists h (by omega) (i:=0) (by omega)
  refine ⟨1-t%2,by omega,?_⟩
  intro i hi a f
  have z : i%2=t%2 := by
    rcases le_total i t with g|g
    · exact doubles h hn l g (by omega) f u
    · exact (doubles h hn l g hi u f).symm
  omega

theorem odd_short (h : Near w n) (hn : 12≤n) (l : Long w n) (p : Period w n d)
    (a : d%2≠0) : n-d≤4 := by
  by_contra t
  obtain ⟨i,_,r,u⟩ := double_exists h (by omega) (i:=0) (by omega)
  have g : Double w (i+d) := by
    unfold Double at *
    rw [← p i (by omega),show i+d+1=i+1+d by omega,←p (i+1) (by omega)]
    exact u
  have := doubles h hn l (by omega) (by omega) u g
  omega

end Borders
