import Align

namespace Borders

def mu (v : Word) (i : Nat) := if i%2=0 then v (i/2) else !(v (i/2))

def crop (v : Word) (a i : Nat) := mu v (i+a)

structure Cut (w : Word) (n : Nat) (v : Word) (m a b : Nat) : Prop where
  left : a≤1
  right : b≤1
  size : n+a+b=2*m
  read : ∀ i<n, w i=crop v a i

variable {w v : Word} {n m a b d i j : Nat}

theorem shift_mu (v : Word) (i d : Nat) :
    mu v i=mu v (i+2*d) ↔ v (i/2)=v (i/2+d) := by
  rw [mu,mu,show (i+2*d)/2=i/2+d by omega,show (i+2*d)%2=i%2 by omega]
  split <;> simp

theorem decompose (h : Near w n) (hn : 12≤n) (l : Long w n) :
    ∃ v m a b, Cut w n v m a b := by
  obtain ⟨a,ha,z⟩ := alignment h hn l
  let v := fun j => if 2*j<a then !(w 0) else w (2*j-a)
  refine ⟨v,(n+a+1)/2,a,(n+a)%2,ha,by omega,by omega,?_⟩
  intro i hi
  rw [crop,mu]
  dsimp [v]
  split
  · rw [ite_eq_right (by omega),show 2*((i+a)/2)-a=i by omega]
  · split
    · rw [show i=0 by omega,Bool.not_not]
    rename_i t f
    have e := z (i-1) (by omega) (by omega)
    rw [show i-1+1=i by omega] at e
    rw [show 2*((i+a)/2)-a=i-1 by omega]
    exact (by decide : ∀ p q : Bool, p≠q → q=(!p)) _ _ e

theorem Cut.at_shift (h : Cut w n v m a b) (t : i+2*d<n) :
    w i=w (i+2*d) ↔ v ((i+a)/2) = v ((i+a)/2+d) := by
  rw [h.read i (by omega),h.read _ t,crop,crop,show i+2*d+a=i+a+2*d by omega,shift_mu]

theorem Cut.even (h : Cut w n v m a b) (t : 2*d<n) :
    Period w n (2*d) ↔ Period v m d := by
  have := h.left
  have := h.right
  have := h.size
  constructor
  · intro f j hj
    have u : 2*j-a+2*d<n := by omega
    have q := (h.at_shift u).mp (f _ u)
    rwa [show (2*j-a+a)/2=j by omega] at q
  · intro f i hi
    exact (h.at_shift hi).mpr (f _ (by omega))

theorem Cut.descend (h : Cut w n v m a b) (g : Near w n) : Near v m := by
  have := h.left
  have := h.right
  have := h.size
  intro i d hd t f
  by_contra fail
  have q : 2*i-a+2*(2*d)<n := by omega
  have r : Copy w (2*i-a) (2*d) := by
    intro j hj
    rw [show 2*i-a+2*d+j=2*i-a+j+2*d by omega,h.at_shift (by omega)]
    let s := (2*i-a+j+a)/2-i
    have e := f s (by dsimp [s];omega)
    rw [show i+d+s=i+s+d by omega,show i+s=(2*i-a+j+a)/2 by dsimp [s];omega] at e
    exact e
  have := g _ _ (by omega) q r
  omega

end Borders
