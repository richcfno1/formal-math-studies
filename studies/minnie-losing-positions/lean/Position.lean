import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Linarith

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

abbrev Pos := Multiset ℕ
def AtLeast (a : ℕ) (X : Pos) := ∀ x ∈ X, a ≤ x
def Uniform (a : ℕ) (X : Pos) := ∀ x ∈ X, x=a
def put (a : ℕ) (X : Pos) := if a=0 then X else a ::ₘ X
def Move (H J : Pos) : Prop :=
  ∃ (a b : ℕ) (X : Pos), H=a ::ₘ X ∧ b<a ∧ AtLeast (a-b) X ∧ J=put b X

variable {a b c m r : ℕ} {X Y H J : Pos}

@[simp] theorem floor_nil (a : ℕ) : AtLeast a 0 := by simp [AtLeast]
@[simp] theorem floor_cons : AtLeast a (b ::ₘ X) ↔ a≤b ∧ AtLeast a X := by
  simp [AtLeast]
@[simp] theorem uniform_cons : Uniform a (b ::ₘ X) ↔ b=a ∧ Uniform a X := by
  simp [Uniform]
theorem AtLeast.mono (h : AtLeast a X) (e : b≤a) : AtLeast b X :=
  fun x hx => e.trans (h x hx)
theorem Uniform.bound (h : Uniform a X) : AtLeast a X :=
  fun x hx => (h x hx).ge

theorem split_min (h : X≠0) : ∃ m Y, X=m ::ₘ Y ∧ AtLeast m Y := by
  induction X using Multiset.induction_on with
  | empty => exact False.elim (h rfl)
  | cons a X ih =>
    by_cases e : X=0
    · exact ⟨a,X,rfl,e ▸ floor_nil a⟩
    obtain ⟨b,Y,rfl,hb⟩ := ih e
    rcases le_total a b with t|t
    · exact ⟨a,_,rfl,floor_cons.mpr ⟨t,hb.mono t⟩⟩
    exact ⟨b,_,cons_swap _ _ _,floor_cons.mpr ⟨t,hb⟩⟩

@[simp] theorem put_zero (X : Pos) : put 0 X=X := rfl
theorem put_pos (h : 0<a) (X : Pos) : put a X=a ::ₘ X := by simp [put,h.ne']
@[simp] theorem put_total (a : ℕ) (X : Pos) : (put a X).sum=a+X.sum := by
  by_cases h : a=0
  · simp [h]
  rw [put_pos (by omega),sum_cons]
theorem put_swap (a b : ℕ) (X : Pos) : put b (a ::ₘ X)=a ::ₘ put b X := by
  by_cases h : b=0
  · simp [h]
  rw [put_pos (by omega),put_pos (by omega),cons_swap]

theorem Move.smaller (h : Move H J) : J.sum < H.sum := by
  obtain ⟨a,b,X,rfl,d,_,rfl⟩ := h
  rw [put_total,sum_cons]
  omega
theorem Move.valid (h : Move H J) : AtLeast 1 J := by
  obtain ⟨a,b,X,rfl,d,f,rfl⟩ := h
  have k := f.mono (show 1≤a-b by omega)
  rcases eq_or_ne b 0 with t|t
  · simpa [t] using k
  rw [put_pos (by omega)]
  exact floor_cons.mpr ⟨by omega,k⟩

def N (H : Pos) : Prop := ∃ J : Pos, ∃ _h : Move H J, ¬ N J
termination_by H.sum
decreasing_by exact Move.smaller (by assumption)

def P (H : Pos) := ¬N H

theorem win_iff : N H ↔ ∃ J, Move H J ∧ P J := by
  rw [N]
  simp only [P,exists_prop]
theorem lose_iff : P H ↔ ∀ J, Move H J → N J := by
  rw [P,win_iff]
  simp [P]
theorem P_zero : P 0 := by
  apply lose_iff.mpr
  intro J h
  have e := h.smaller
  simp at e

theorem win_by (h : Move H J) (k : P J) : N H := win_iff.mpr ⟨J,h,k⟩
theorem Move.erase (ha : 0<a) (h : AtLeast a X) : Move (a ::ₘ X) X :=
  ⟨a,0,X,rfl,ha,h,rfl⟩
theorem Move.reduce (h : b<a) (g : AtLeast (a-b) X) :
    Move (a ::ₘ X) (put b X) := ⟨a,b,X,rfl,h,g,rfl⟩
theorem Move.keep (hb : 0<b) (h : b<a) (g : AtLeast (a-b) X) :
    Move (a ::ₘ X) (b ::ₘ X) := put_pos hb X ▸ Move.reduce h g
theorem Move.other (h : b<a) (g : AtLeast (a-b) X) (hc : a-b ≤ c) :
    Move (c ::ₘ a ::ₘ X) (c ::ₘ put b X) :=
  ⟨a,b,c ::ₘ X,cons_swap _ _ _,h,floor_cons.mpr ⟨hc,g⟩,(put_swap c b X).symm⟩

theorem move_cases (h : Move (c ::ₘ X) J) :
    (∃ b, b<c ∧ J=put b X) ∨
    ∃ (a b : ℕ) (Y : Pos), X=a ::ₘ Y ∧ b<a ∧ a-b≤c ∧ J=c ::ₘ put b Y := by
  obtain ⟨a,b,Y,e,r,g,rfl⟩ := h
  rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩|⟨_,Z,rfl,rfl⟩
  · exact .inl ⟨_,r,rfl⟩
  exact .inr ⟨a,b,Z,rfl,r,(floor_cons.mp g).1,put_swap _ _ _⟩

theorem win_single (h : 0<a) : N ({a} : Pos) :=
  win_by (Move.erase h (floor_nil _)) P_zero

end
end Minnie
