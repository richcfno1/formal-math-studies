import Std

/-!
# Inserting a fixed point into a descending cycle

At the insertion site b the descending path b+3,b+2,b+1,b,b−1 becomes
b+3,b,b+1,b−1. The omitted point b+2 is fixed. The remaining permutation
is conjugate, via liftPos, to the original cycle on one fewer position.
Two disjoint insertions suffice for both kinds of tiles.
-/
namespace IGrid

def repeatMap (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => f (repeatMap f n x)

theorem repeatMap_add (f : Nat → Nat) (a b x : Nat) :
    repeatMap f (a+b) x = repeatMap f b (repeatMap f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,repeatMap,repeatMap,ih]

theorem repeatMap_first (f : Nat → Nat) (a x : Nat) :
    repeatMap f (a+1) x = repeatMap f a (f x) := by
  rw [Nat.add_comm,repeatMap_add]
  rfl

theorem repeatMap_fixed {f : Nat → Nat} {x : Nat} (e : f x=x) (n : Nat) :
    repeatMap f n x=x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatMap,ih,e]

namespace Closure

def base (l s x : Nat) :=
  if x=0 then l-1 else if l≤x then x else
  if x=s then s+1 else if x=s+1 then s-1 else
  if x=s+2 then s+2 else if x=s+3 then s else x-1

def splice (f : Nat → Nat) (b x : Nat) :=
  if x=b then b+1 else if x=b+1 then b-1 else
  if x=b+2 then b+2 else if x=b+3 then b else f x

def liftPos (b i : Nat) :=
  if i<b then i else if i=b then b+1 else if i=b+1 then b else i+1

theorem covered (b x : Nat) : x=b+2 ∨ ∃ i, x = liftPos b i := by
  by_cases h : x=b+2
  · exact .inl h
  right
  by_cases low : x<b
  · exact ⟨x,by simp [liftPos,low]⟩
  by_cases eq : x=b
  · exact ⟨b+1,by unfold liftPos;repeat' first | omega | split⟩
  by_cases adj : x=b+1
  · exact ⟨b,by unfold liftPos;repeat' first | omega | split⟩
  exact ⟨x-1,by unfold liftPos;repeat' first | omega | split⟩

theorem conjugate {l s b : Nat} (pos : 0<b) (room : b+4≤s) (le : s≤l) (i : Nat) :
    splice (base l s) b (liftPos b i) = liftPos b (base (l-1) (s-1) i) := by
  by_cases low : i ≤ b+1
  · by_cases first : i<b
    · rw [show liftPos b i=i by simp [liftPos,first]]
      have simple : splice (base l s) b i=base l s i := by
        unfold splice
        repeat' first | omega | split
      rw [simple]
      by_cases zero : i=0
      · rw [zero,show base l s 0=l-1 by simp [base],
          show base (l-1) (s-1) 0=l-1-1 by simp [base]]
        unfold liftPos
        repeat' first | omega | split
      have e : base (l-1) (s-1) i=i-1 := by
        unfold base
        repeat' first | omega | split
      rw [e,liftPos,ite_eq_left (by omega)]
      unfold base
      repeat' first | omega | split
    have e : base (l-1) (s-1) i=i-1 := by
      unfold base
      repeat' first | omega | split
    rw [e]
    rcases (show i=b ∨ i=b+1 by omega) with z|z <;> subst i
    · rw [show liftPos b b=b+1 by simp [liftPos]]
      unfold splice liftPos
      repeat' first | omega | split
    · rw [show liftPos b (b+1)=b by simp [liftPos]]
      unfold splice liftPos
      repeat' first | omega | split
  rw [show liftPos b i = i+1 by unfold liftPos;repeat' first | omega | split]
  by_cases near : i=b+2
  · have e : base (l-1) (s-1) i=i-1 := by
      unfold base
      repeat' first | omega | split
    rw [e]
    unfold splice liftPos
    repeat' first | omega | split
  have eq : splice (base l s) b (i+1) = base l s (i+1) := by
    unfold splice
    repeat' first | omega | split
  rw [eq]
  have high : b+1 < base (l-1) (s-1) i := by
    unfold base
    repeat' first | omega | split
  rw [liftPos,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold base
  repeat' first | omega | split

theorem inserted {l s b n : Nat} (pos : 0<b) (room : b+4≤s) (le : s≤l)
    (small : ∀ x, repeatMap (base (l-1) (s-1)) n x = x) (x : Nat) :
    repeatMap (splice (base l s) b) n x = x := by
  rcases covered b x with rfl | ⟨i,rfl⟩
  · exact repeatMap_fixed (by unfold splice;repeat' first | omega | split) _
  have push (d : Nat) : repeatMap (splice (base l s) b) d (liftPos b i) =
      liftPos b (repeatMap (base (l-1) (s-1)) d i) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [repeatMap,ih,conjugate pos room le,repeatMap]
  rw [push,small]

theorem plain (l x : Nat) : repeatMap (base l l) l x = x := by
  by_cases out : l ≤ x
  · exact repeatMap_fixed (by unfold base;repeat' first | omega | split) _
  have down (j d : Nat) (hj : j<l) (hd : d≤j) : repeatMap (base l l) d j = j-d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [repeatMap,ih (by omega)]
      unfold base
      repeat' first | omega | split
  have first := down x x (by omega) (by omega)
  have rest := down (l-1) (l-x-1) (by omega) (by omega)
  have e := repeatMap_add (base l l) (x+1) (l-x-1) x
  rw [show x+1+(l-x-1)=l by omega,show repeatMap (base l l) (x+1) x =
    base l l (repeatMap (base l l) x x) from rfl, first,Nat.sub_self,
    show base l l 0=l-1 by simp [base],rest] at e
  omega

theorem edited {l s : Nat} (pos : 0<s) (room : s+4≤l) (x : Nat) :
    repeatMap (base l s) (l-1) x = x := by
  have he : base l s = splice (base l l) s := by
    funext j
    unfold splice base
    repeat' first | omega | split
  rw [he]
  exact inserted pos room (Nat.le_refl _) (plain _) _

end Closure
end IGrid
