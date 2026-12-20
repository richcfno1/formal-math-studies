import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

namespace Lights

open SimpleGraph
open scoped Classical

variable {V : Type} {l : ℕ}

abbrev State (V : Type) (l : ℕ) := V → ZMod l

noncomputable def press (G : SimpleGraph V) (u : V) (b : State V l) : State V l :=
  fun v => b v + if v=u ∨ G.Adj v u then 1 else 0

inductive Play (G : SimpleGraph V) (b : State V l) : State V l → Prop where
  | start : Play G b b
  | more {c} (h : Play G b c) (u : V) : Play G b (press G u c)

def Winnable (G : SimpleGraph V) (l : ℕ) := ∀ b : State V l, Play G b 0

variable {G : SimpleGraph V} [Fintype V]

noncomputable def change (G : SimpleGraph V) (x : State V l) : State V l :=
  fun v => ∑ u, if v=u ∨ G.Adj v u then x u else 0

theorem change_sub (G : SimpleGraph V) (x y : State V l) :
    change G (x-y) = change G x-change G y := by
  funext v
  simp only [change,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp

theorem change_add (G : SimpleGraph V) (x y : State V l) :
    change G (x+y) = change G x+change G y := by
  funext v
  simp only [change,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp

theorem change_zero (G : SimpleGraph V) : change G (0 : State V l) = 0 := by
  ext v
  simp [change]

theorem one_press (G : SimpleGraph V) (u : V) (b : State V l) :
    press G u b=b+change G (Pi.single u 1) := by
  funext v
  simp only [press,Pi.add_apply,change]
  congr 1
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ ne
    simp [ne]
  · simp

theorem reachable {b c : State V l} (h : Play G b c) : ∃ x, b+change G x=c := by
  induction h with
  | start => exact ⟨0,by simp [change_zero]⟩
  | more h u ih =>
    obtain ⟨x,rfl⟩ := ih
    exact ⟨x+Pi.single u 1,by rw [change_add,one_press,add_assoc]⟩

theorem repeat_press {b c : State V l} (h : Play G b c) (u : V) (r : ℕ) :
    Play G b (c+change G (Pi.single u (r:ZMod l))) := by
  induction r with
  | zero => simpa [change_zero]
  | succ r ih =>
    have a := Play.more ih u
    rw [one_press,add_assoc,← change_add] at a
    have p : (Pi.single u (r:ZMod l) + Pi.single u (1:ZMod l) : State V l)=
        Pi.single u ((r+1:ℕ):ZMod l) := by
      funext v
      simp only [Pi.single_apply,Pi.add_apply,Nat.cast_add,Nat.cast_one]
      split <;> simp
    rwa [p] at a

theorem execute [NeZero l] (G : SimpleGraph V) (b x : State V l) :
    Play G b (b+change G x) := by
  have h (S : Finset V) :
      Play G b (b+change G (∑ u ∈ S,Pi.single u (x u))) := by
    induction S using Finset.induction_on with
    | empty => simpa [change_zero] using (Play.start (G:=G) (b:=b))
    | @insert u S e ih =>
      have t := repeat_press ih u (x u).val
      rw [ZMod.natCast_zmod_val,add_assoc,← change_add] at t
      rw [Finset.sum_insert e,add_comm (Pi.single u (x u) : State V l)]
      exact t
  have p : (∑ u,Pi.single u (x u) : State V l)=x := by
    funext v
    simp [Finset.sum_apply]
  simpa only [p] using h Finset.univ

theorem winnable_iff [NeZero l] :
    Winnable G l ↔ Function.Surjective (change G (l:=l)) := by
  constructor
  · intro h x
    obtain ⟨z,t⟩ := reachable (h (-x))
    exact ⟨z,by simpa using congrArg (x+·) t⟩
  · intro h x
    obtain ⟨y,t⟩ := h (-x)
    simpa [t] using execute G x y

theorem win_of_kernel [NeZero l]
    (h : ∀ x : State V l, change G x=0 → x=0) : Winnable G l := by
  apply winnable_iff.mpr
  apply Finite.injective_iff_surjective.mp
  intro x y e
  exact sub_eq_zero.mp (h (x-y) (by rw [change_sub,e,sub_self]))

end Lights
