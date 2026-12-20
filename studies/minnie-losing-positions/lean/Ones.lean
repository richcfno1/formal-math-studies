import Classes

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

theorem oneLose (ih : Earlier n) (l : 1+X.sum=n) (h : X.sum%2=1) (p : N X) :
    P (1 ::ₘ X) := by
  apply lose_iff.mpr
  intro J g
  have valid := g.valid
  rcases move_cases g with ⟨b,hb,rfl⟩|⟨a,b,Y,rfl,hb,d,rfl⟩
  · rw [show b=0 by omega,put_zero]
    exact p
  rw [sum_cons] at l h
  have f := (floor_cons.mp valid).2
  exact (ih (1+(put b Y).sum) (by rw [put_total]; omega)).oneWin rfl f (by rw [put_total]; omega)

theorem oddTail (ih : Earlier n) (l : a+X.sum=n) (ha : 2≤a) (h : AtLeast a X)
    (e : X.sum%2=1) : N (a ::ₘ X) := by
  by_cases p : N X
  · exact win_by (Move.keep (by decide : 0<1) (by omega) (h.mono (by omega)))
      ((ih (1+X.sum) (by omega)).oneLose rfl e p)
  exact win_by (Move.erase (by omega) h) p

theorem fours_even (h : Uniform 4 X) : X.sum%2=0 := by
  induction X using Multiset.induction_on with
  | empty => rfl
  | cons a X ih =>
    obtain ⟨rfl,g⟩ := uniform_cons.mp h
    rw [sum_cons]
    have := ih g
    omega

theorem fours (ih : Earlier n) (l : 3+X.sum=n) (h : Uniform 4 X) : N (3 ::ₘ X) := by
  by_cases e : X=0
  · subst X
    exact win_single (by decide)
  obtain ⟨m,Y,rfl,_⟩ := split_min e
  obtain ⟨rfl,g⟩ := uniform_cons.mp h
  rw [sum_cons] at l
  have p := (ih (3+Y.sum) (by omega)).fours rfl g
  have q := fours_even g
  have a := (ih (1+(3 ::ₘ Y).sum) (by rw [sum_cons]; omega)).oneLose rfl
    (by rw [sum_cons]; omega) p
  rw [cons_swap]
  exact win_by (Move.keep (by decide) (by decide) (floor_cons.mpr
    ⟨by decide,g.bound.mono (by decide)⟩)) a

theorem remove_one (ih : Earlier n) (l : 1+X.sum=n) (e : X.sum%2=0)
    (t : ∃ a Y, X=(a+1) ::ₘ Y ∧ AtLeast 1 Y ∧ N (put a Y)) :
    N (1 ::ₘ X) := by
  obtain ⟨a,Y,rfl,g,p⟩ := t
  rw [sum_cons] at l e
  have q := (ih (1+(put a Y).sum) (by rw [put_total]; omega)).oneLose
    rfl (by rw [put_total]; omega) p
  exact win_by (Move.other (Nat.lt_succ_self a) (g.mono (by omega)) (by omega)) q

theorem oneWin (ih : Earlier n) (l : 1+X.sum=n) (h : AtLeast 1 X) (e : X.sum%2=0) :
    N (1 ::ₘ X) := by
  by_cases nil : X=0
  · subst X
    exact win_single (by decide)
  apply remove_one ih l e
  obtain ⟨m,Y,rfl,g⟩ := split_min nil
  have f := floor_cons.mp h
  rw [sum_cons] at l e
  by_cases odd : m%2=1 ∧ 3≤m
  · obtain ⟨a,rfl⟩ : ∃ a, m=a+1 := ⟨m-1,by omega⟩
    refine ⟨a,Y,rfl,f.2,?_⟩
    rw [put_pos (by omega)]
    exact (ih (a+Y.sum) (by omega)).oddTail rfl (by omega) (g.mono (by omega)) (by omega)
  by_cases big : ∃ y∈Y, m<y
  · obtain ⟨y,hy,d⟩ := big
    obtain ⟨Z,rfl⟩ := exists_cons_of_mem hy
    obtain ⟨a,rfl⟩ : ∃ a, y=a+1 := ⟨y-1,by omega⟩
    have b := (floor_cons.mp g).2
    refine ⟨a,m ::ₘ Z,cons_swap _ _ _,floor_cons.mpr ⟨f.1,b.mono f.1⟩,?_⟩
    rw [put_pos (by omega),cons_swap]
    rw [sum_cons] at l e
    have bd : AtLeast m (a ::ₘ Z) := floor_cons.mpr ⟨by omega,b⟩
    by_cases m1 : m=1
    · subst m
      exact (ih (1+(a ::ₘ Z).sum) (by rw [sum_cons]; omega)).oneWin
        rfl bd (by rw [sum_cons]; omega)
    exact (ih (m+(a ::ₘ Z).sum) (by rw [sum_cons]; omega)).oddTail
      rfl (by omega) bd (by rw [sum_cons]; omega)
  have uni : Uniform m Y := by
    intro a ha
    have := g a ha
    have : ¬m<a := fun c => big ⟨a,ha,c⟩
    omega
  by_cases m1 : m=1
  · subst m
    have z : Y≠0 := by intro u; subst Y; simp at e
    obtain ⟨a,Z,rfl,_⟩ := split_min z
    obtain ⟨rfl,b⟩ := uniform_cons.mp uni
    rw [sum_cons] at l e
    exact ⟨0,_,rfl,f.2,(ih (1+Z.sum) (by omega)).oneWin rfl b.bound (by omega)⟩
  by_cases m2 : m=2
  · subst m
    exact ⟨1,_,rfl,f.2,(ih (1+Y.sum) (by omega)).oneWin rfl f.2 (by omega)⟩
  by_cases m4 : m=4
  · subst m
    exact ⟨3,_,rfl,f.2,(ih (3+Y.sum) (by omega)).fours rfl uni⟩
  have d : 6≤m := by omega
  obtain ⟨a,rfl⟩ : ∃ a, m=a+1 := ⟨m-1,by omega⟩
  refine ⟨a,Y,rfl,f.2,?_⟩
  rw [put_pos (by omega)]
  exact (ih (a+Y.sum) (by omega)).large rfl (by omega) (g.mono (by omega)) (g.mono d)

end
end Minnie
