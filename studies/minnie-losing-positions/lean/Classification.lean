import Twos

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

theorem threeLose (ih : Earlier n) (l : 3+X.sum=n) (h : AtLeast 6 X)
    (e : X.sum%2=0) (t : ¬TypeTwo X) (p : N X) : P (3 ::ₘ X) := by
  apply lose_iff.mpr
  intro J g
  rcases move_cases g with ⟨b,hb,rfl⟩ | ⟨a,b,Y,rfl,hb,d,rfl⟩
  · rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl
    · exact p
    · exact (ih (1+X.sum) (by omega)).oneWin rfl (h.mono (by decide)) e
    exact (ih (2+X.sum) (by omega)).twoWin rfl (h.mono (by decide)) e (.inr t)
  have z := floor_cons.mp h
  rw [sum_cons] at l e
  rw [put_pos (by omega)]
  by_cases sub : a=b+2
  · subst a
    have f : AtLeast 4 (b ::ₘ Y) := floor_cons.mpr ⟨by omega,z.2.mono (by decide)⟩
    have q : TypeTwo (b ::ₘ Y) := by
      by_contra u
      apply t
      rw [toggle,put_pos (by omega)]
      exact u
    have u : 3 ∉ b ::ₘ Y := fun a => by have := f 3 a; omega
    exact win_by (Move.keep (by decide : 0<2) (by decide) (f.mono (by decide)))
      ((ih (2+(b ::ₘ Y).sum) (by rw [sum_cons]; omega)).twoLose rfl
        (f.mono (by decide)) u (by rw [sum_cons]; omega) q)
  exact (ih (3+(b ::ₘ Y).sum) (by rw [sum_cons]; omega)).oddTail rfl (by decide)
    (floor_cons.mpr ⟨by omega,z.2.mono (by decide)⟩) (by rw [sum_cons]; omega)

theorem large (ih : Earlier n) (l : a+X.sum=n) (ha : 4≤a)
    (h : AtLeast a X) (g : AtLeast 6 X) : N (a ::ₘ X) := by
  by_cases p : N X
  · by_cases o : X.sum%2=1
    · exact win_by (Move.keep (by decide : 0<1) (by omega) (h.mono (by omega)))
        ((ih (1+X.sum) (by omega)).oneLose rfl o p)
    have e : X.sum%2=0 := by omega
    by_cases t : TypeTwo X
    · exact win_by (Move.keep (by decide : 0<2) (by omega) (h.mono (by omega)))
        ((ih (2+X.sum) (by omega)).twoLose rfl (g.mono (by decide))
          (fun a => by have := g 3 a; omega) e t)
    exact win_by (Move.keep (by decide : 0<3) (by omega) (h.mono (by omega)))
      ((ih (3+X.sum) (by omega)).threeLose rfl g e t p)
  exact win_by (Move.erase (by omega) h) p

theorem twoTail (ih : Earlier n) (l : X.sum=n) (h : AtLeast 2 X)
    (u : 3∉X) (e : X.sum%2=0) (t : TypeTwo X) : N X := by
  have nil : X ≠ 0 := by intro a; subst X; exact not_nil t
  obtain ⟨a,Y,rfl,g⟩ := split_min nil
  have z := floor_cons.mp h
  have f : 3∉Y := fun b => u (mem_cons_of_mem b)
  have j : a≠3 := by intro a; subst_vars; exact u (mem_cons_self _ _)
  rw [sum_cons] at l e
  rcases (show a=2 ∨ a=4 ∨ a=5 ∨ 6≤a by omega) with rfl|rfl|rfl|a6
  · exact twoWin ih l g (by omega) (.inr ((toggle_two Y).mp t))
  · exact win_by (Move.keep (by decide : 0<2) (by decide) (g.mono (by decide)))
      ((ih (2+Y.sum) (by omega)).twoLose rfl z.2 f (by omega) ((same_four Y).mp t))
  · exact oddTail ih l (by decide) g (by omega)
  exact large ih l (by omega) g (g.mono a6)

theorem classify (n : ℕ) : Results n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact ⟨fun h => oneWin ih h, fun h => oneLose ih h, fun h => oddTail ih h, fun h => fours ih h,
      fun h => twoLose ih h, fun h => twoWin ih h, fun h => threeLose ih h, fun h => large ih h,
      fun h => twoTail ih h⟩

end
end Minnie
