import Fives

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

def Core (H : Pos) :=
  (∃ X : Pos, H=2 ::ₘ X ∧ AtLeast 2 X ∧ X.sum%2=0 ∧ 3∉X ∧ TypeTwo X) ∨
  (∃ X : Pos, H=3 ::ₘ X ∧ AtLeast 3 X ∧ Triple X) ∨
  (∃ X : Pos, H=4 ::ₘ X ∧ Uniform 4 X ∧ X.card%2=1) ∨
  (∃ X : Pos, H=5 ::ₘ X ∧ Quint X)

def Losing (H : Pos) :=
  H=0 ∨ Core H ∨ (∃ X : Pos, H=1 ::ₘ X ∧ X.sum%2=1 ∧ ¬Core X)

theorem Core.sound (h : Core H) : P H := by
  rcases h with ⟨X,rfl,l,c⟩|⟨X,rfl,l,c⟩|⟨X,rfl,c,u⟩|⟨X,rfl,c⟩
  · exact (two_iff l).mpr c
  · exact (three_iff l).mpr c
  · exact (four_iff c.bound).mpr ⟨c,u⟩
  exact (five_iff c.2.2.2.1.bound).mpr c

theorem P.core (h : P H) (l : AtLeast 2 H) (e : H≠0) : Core H := by
  obtain ⟨m,Y,rfl,g⟩ := split_min e
  have d := (floor_cons.mp l).1
  rcases (show m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ 6≤m by omega) with rfl|rfl|rfl|rfl|d6
  · exact .inl ⟨_,rfl,g,(two_iff g).mp h⟩
  · exact .inr (.inl ⟨_,rfl,g,(three_iff g).mp h⟩)
  · exact .inr (.inr (.inl ⟨_,rfl,(four_iff g).mp h⟩))
  · exact .inr (.inr (.inr ⟨_,rfl,(five_iff g).mp h⟩))
  exact False.elim (h (large_win (by omega) g (g.mono d6)))

theorem positive_without_one (l : AtLeast 1 X) (d : 1∉X) : AtLeast 2 X := by
  intro a ha
  have h := l a ha
  have b : a≠1 := fun f => d (f ▸ ha)
  omega

theorem odd_core (l : AtLeast 1 X) (e : X.sum%2=1) : P X ↔ Core X := by
  refine ⟨?_,Core.sound⟩
  intro p
  have b : 1∉X := by
    intro h
    obtain ⟨Y,rfl⟩ := exists_cons_of_mem h
    rw [sum_cons] at e
    exact p ((classify _).oneWin rfl (floor_cons.mp l).2 (by omega))
  exact p.core (positive_without_one l b) (by intro h; subst X; simp at e)

theorem all_heaps (H : Multiset ℕ) (l : AtLeast 1 H) : P H ↔ Losing H := by
  constructor
  · intro p
    by_cases z : H=0
    · exact .inl z
    by_cases d : 1∈H
    · obtain ⟨X,rfl⟩ := exists_cons_of_mem d
      obtain ⟨a,b⟩ := (one_iff (floor_cons.mp l).2).mp p
      exact .inr (.inr ⟨_,rfl,a,fun t => t.sound b⟩)
    exact .inr (.inl (p.core (positive_without_one l d) z))
  rintro (rfl|c|⟨X,rfl,e,t⟩)
  · exact P_zero
  · exact c.sound
  have g := (floor_cons.mp l).2
  apply (one_iff g).mpr
  refine ⟨e,?_⟩
  by_contra p
  exact t ((odd_core g e).mp p)

end
end Minnie
