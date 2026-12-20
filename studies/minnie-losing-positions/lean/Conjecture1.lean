import Classification

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

theorem one_iff (h : AtLeast 1 X) : P (1 ::ₘ X) ↔ X.sum%2=1 ∧ N X := by
  have t := classify (1+X.sum)
  constructor
  · intro p
    exact ⟨by by_contra d; exact p (t.oneWin rfl h (by omega)),
      lose_iff.mp p _ (Move.erase (by decide) h)⟩
  exact fun p => t.oneLose rfl p.1 p.2

theorem odd_tail (d : 2≤a) (h : AtLeast a X) (e : X.sum%2=1) : N (a ::ₘ X) :=
  (classify _).oddTail rfl d h e

theorem two_iff (h : AtLeast 2 X) :
    P (2 ::ₘ X) ↔ X.sum%2=0 ∧ 3∉X ∧ TypeTwo X := by
  have t := classify (2+X.sum)
  constructor
  · intro p
    have e : X.sum%2=0 := by by_contra d; exact p (odd_tail le_rfl h (by omega))
    exact ⟨e,fun u => p (t.twoWin rfl h e (.inl u)),
      by by_contra u; exact p (t.twoWin rfl h e (.inr u))⟩
  exact fun p => t.twoLose rfl h p.2.1 p.1 p.2.2

theorem large_win (d : 4≤a) (h : AtLeast a X) (f : AtLeast 6 X) : N (a ::ₘ X) :=
  (classify _).large rfl d h f

def Hypothesis (H : Pos) : Prop :=
  ∃ (a b : ℕ) (X : Pos), H=a ::ₘ b ::ₘ X ∧ a≤b ∧ AtLeast b X ∧ 3<a ∧ 5<b

theorem conjecture1 (H : Multiset ℕ) (h : Hypothesis H) : N H := by
  obtain ⟨a,b,X,rfl,l,g,u,v⟩ := h
  exact large_win u (floor_cons.mpr ⟨l,g.mono l⟩) (floor_cons.mpr ⟨v,g.mono v⟩)

def target (X : Pos) := if X.sum%2=1 then 1 else if TypeTwo X then 2 else 3

theorem rest_win (h : AtLeast 6 X) (e : X≠0) : N X := by
  obtain ⟨m,Y,rfl,g⟩ := split_min e
  have a := floor_cons.mp h
  exact large_win (by omega) g a.2

theorem winning_move (d : 4≤a) (h : AtLeast a X) (f : AtLeast 6 X) (e : X≠0) :
    Move (a ::ₘ X) (target X ::ₘ X) ∧ P (target X ::ₘ X) := by
  have p := rest_win f e
  have b : 0<target X ∧ target X≤3 := by unfold target; split_ifs <;> omega
  refine ⟨Move.keep b.1 (by omega) (h.mono (by omega)),?_⟩
  unfold target
  split
  · exact (classify _).oneLose rfl (by assumption) p
  split
  · exact (classify _).twoLose rfl (f.mono (by decide))
      (fun a => by have := f 3 a; omega) (by omega) (by assumption)
  exact (classify _).threeLose rfl f (by omega) (by assumption) p

theorem unique_reduction (d : 4≤a) (h : AtLeast a X) (f : AtLeast 6 X) (e : X≠0)
    (l : b<a) : P (put b X) ↔ b=target X := by
  have z := (winning_move d h f e).2
  have r : 0<target X ∧ target X≤3 := by unfold target; split_ifs <;> omega
  constructor
  · intro p
    by_cases u : b=0
    · subst b
      exact False.elim (p (rest_win f e))
    rw [put_pos (by omega)] at p
    rcases lt_trichotomy b (target X) with lt|eq|gt
    · exact False.elim (z (win_by (Move.keep (by omega) lt (h.mono (by omega))) p))
    · exact eq
    exact False.elim (p (win_by (Move.keep r.1 gt (h.mono (by omega))) z))
  intro g
  rw [g,put_pos r.1]
  exact z

end
end Minnie
