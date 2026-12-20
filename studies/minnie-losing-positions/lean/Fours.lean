import Threes

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {a b c m r : ℕ} {X Y H J : Pos}

theorem uniform_even (h : Uniform 4 X) : ¬TypeTwo X := by
  induction X using Multiset.induction_on with
  | empty => exact not_nil
  | cons a X ih =>
    obtain ⟨rfl,g⟩ := uniform_cons.mp h
    rw [same_four]
    exact ih g

theorem four_others (h : Uniform 4 X) (d : b<4) (z : 0<b) : N (put b X) := by
  have g := h.bound
  have f := fours_even h
  rcases (show b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl
  · exact (classify _).oneWin rfl (g.mono (by decide)) f
  · exact (classify _).twoWin rfl (g.mono (by decide)) f (.inr (uniform_even h))
  exact (classify _).fours rfl h

theorem four_uniform (h : Uniform 4 X) : P X ↔ X.card%2=0 := by
  induction X using Multiset.induction_on with
  | empty => exact iff_of_true P_zero rfl
  | cons a X ih =>
    obtain ⟨rfl,g⟩ := uniform_cons.mp h
    have r := ih g
    rw [card_cons]
    constructor
    · intro p
      have t := lose_iff.mp p _ (Move.erase (by decide) g.bound)
      by_contra d
      exact (r.mpr (by omega)) t
    intro d
    have q : N X := by
      by_contra t
      have := r.mp t
      omega
    have alt : ∀ b, b<4 → N (put b X) := by
      intro b hb
      by_cases z : b=0
      · simpa [z] using q
      exact four_others g hb (by omega)
    apply lose_iff.mpr
    intro J j
    rcases move_cases j with ⟨b,hb,rfl⟩ | ⟨a,b,Y,rfl,hb,_,rfl⟩
    · exact alt _ hb
    have e := (uniform_cons.mp g).1
    subst a
    rw [← put_swap]
    exact alt _ hb

theorem no_small {i : ℕ} (h : AtLeast i X) (e : a<i) : a∉X :=
  fun u => e.not_ge (h a u)

theorem four_iff (l : AtLeast 4 X) :
    P (4 ::ₘ X) ↔ Uniform 4 X ∧ X.card%2=1 := by
  by_cases u : Uniform 4 X
  · rw [four_uniform (uniform_cons.mpr ⟨rfl,u⟩),card_cons]
    exact ⟨fun _ => ⟨u,by omega⟩,fun d => by omega⟩
  refine iff_of_false ?_ (fun a => u a.1)
  intro p
  have e : X.sum%2=0 := by
    by_contra d
    exact p (odd_tail (by decide) l (by omega))
  by_cases g : 5∈X
  · obtain ⟨Y,rfl⟩ := exists_cons_of_mem g
    have h := (floor_cons.mp l).2
    rw [sum_cons] at e
    have q := odd_tail (by decide) h (by omega)
    rw [cons_swap] at p
    exact p (win_by (Move.keep (by decide : 0<1) (by decide) (floor_cons.mpr ⟨by decide,h⟩))
      ((classify _).oneLose rfl (by rw [sum_cons]; omega) q))
  have v : 3∉X := no_small l (by decide)
  by_cases c : TypeTwo X
  · exact p (win_by (Move.keep (by decide : 0<2) (by decide) (l.mono (by decide)))
      ((two_iff (l.mono (by decide))).mpr ⟨e,v,c⟩))
  exact p (win_by (Move.keep (by decide : 0<3) (by decide) (l.mono (by decide)))
    ((three_iff (l.mono (by decide))).mpr ⟨e,.inr ⟨v,g,u,c⟩⟩))

end
end Minnie
