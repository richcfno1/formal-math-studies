import Ones

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

theorem twos_other (ih : Earlier n) (l : 2+(a ::ₘ Y).sum=n) (h : AtLeast 2 (a ::ₘ Y))
    (u : 3∉a ::ₘ Y) (e : (a ::ₘ Y).sum%2=0) (t : TypeTwo (a ::ₘ Y))
    (d : b<a) (r : a-b≤2) : N (2 ::ₘ put b Y) := by
  have f := floor_cons.mp h
  have p : a=b+1 ∨ a=b+2 := by omega
  rcases p with rfl|rfl
  · rw [sum_cons] at l e
    rw [put_pos (by omega)]
    by_cases z : b=1
    · subst b
      rw [cons_swap]
      exact (ih (1+(2 ::ₘ Y).sum) (by rw [sum_cons]; omega)).oneWin rfl
        (floor_cons.mpr ⟨by decide,f.2.mono (by decide)⟩) (by rw [sum_cons]; omega)
    exact (ih (2+(b ::ₘ Y).sum) (by rw [sum_cons]; omega)).oddTail rfl (by decide)
      (floor_cons.mpr ⟨by omega,f.2⟩) (by rw [sum_cons]; omega)
  rw [sum_cons] at l e
  exact (ih (2+(put b Y).sum) (by rw [put_total]; omega)).twoWin rfl
    (descend_two h u) (by rw [put_total]; omega) (.inr ((toggle _ _).mp t))

theorem twoLose (ih : Earlier n) (l : 2+X.sum=n) (h : AtLeast 2 X)
    (u : 3∉X) (e : X.sum%2=0) (t : TypeTwo X) : P (2 ::ₘ X) := by
  apply lose_iff.mpr
  intro J g
  rcases move_cases g with ⟨b,hb,rfl⟩ | ⟨a,b,Y,rfl,hb,d,rfl⟩
  · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact (ih X.sum (by omega)).twoTail rfl h u e t
    exact (ih (1+X.sum) (by omega)).oneWin rfl (h.mono (by decide)) e
  exact twos_other ih l h u e t hb d

theorem take_three (ih : Earlier n) (l : 2+(3 ::ₘ Y).sum=n)
    (h : AtLeast 2 (3 ::ₘ Y)) (e : (3 ::ₘ Y).sum%2=0) :
    N (2 ::ₘ 3 ::ₘ Y) := by
  have g := (floor_cons.mp h).2
  rw [sum_cons] at l e
  have p := (ih (2+Y.sum) (by omega)).oddTail rfl (by decide) g (by omega)
  have q := (ih (1+(2 ::ₘ Y).sum) (by rw [sum_cons]; omega)).oneLose rfl
    (by rw [sum_cons]; omega) p
  rw [cons_swap]
  exact win_by (Move.keep (by decide) (by decide) (floor_cons.mpr ⟨by decide,g⟩)) q

theorem twoWin (ih : Earlier n) (l : 2+X.sum=n) (h : AtLeast 2 X)
    (e : X.sum%2=0) (t : 3∈X ∨ ¬TypeTwo X) : N (2 ::ₘ X) := by
  by_cases nil : X=0
  · subst X
    exact win_single (by decide)
  by_cases u : 3∈X
  · obtain ⟨Y,rfl⟩ := exists_cons_of_mem u
    exact take_three ih l h e
  have d := t.resolve_left u
  obtain ⟨a,ha,f⟩ := some_not_five nil d
  obtain ⟨Y,rfl⟩ := exists_cons_of_mem ha
  have z := floor_cons.mp h
  obtain ⟨b,rfl⟩ : ∃ b, a=b+2 := ⟨a-2,by omega⟩
  rw [sum_cons] at l e
  have p := (ih (2+(put b Y).sum) (by rw [put_total]; omega)).twoLose
    rfl (descend_two h u) (no_three u f) (by rw [put_total]; omega)
    (by by_contra q; exact d ((toggle _ _).mpr q))
  exact win_by (Move.other (by omega) (z.2.mono (by omega)) (by omega)) p

end
end Minnie
