import Pairing

namespace HalfTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {a b n c g A B : ℕ}

def coord (z : ZMod n) (a k i : ℕ) (d : Bool) : ZMod n :=
  z + i * (a : ZMod n) + if d then (k : ZMod n) else 0

def twist (A : ℕ) : Bool := decide (A%2=1)

theorem coordinate_inj (z : ZMod n) (hn : n = 2*(g*c)) (hg : 0 < g)
    (hcop : Nat.gcd c A = 1) {i j : ℕ} {b d : Bool} (hi : i < c) (hj : j < c)
    (e : coord z (g*A) (g*c) i b = coord z (g*A) (g*c) j d) : i = j ∧ b = d := by
  have dv : g*c ∣ n := ⟨2,by rw [hn,mul_comm]⟩
  let ρ := ZMod.castHom dv (ZMod (g*c))
  have f (x : ℕ) (q : Bool) :
      ρ (coord z (g*A) (g*c) x q) = ρ z + ↑(g*(A*x)) := by
    have t : ρ ↑(g*c) = 0 := by rw [map_natCast, ZMod.natCast_self]
    unfold coord
    rw [map_add,map_add,map_mul,map_natCast,map_natCast,mul_comm A x, mul_left_comm g x A,
      Nat.cast_mul]
    cases q <;> simp [-Nat.cast_mul,-map_natCast,t] <;> simp
  have l := congrArg ρ e
  rw [f,f,add_right_inj] at l
  have m := Nat.ModEq.mul_left_cancel' hg.ne' ((ZMod.natCast_eq_natCast_iff _ _ _).mp l)
  have ij := (Nat.ModEq.cancel_left_of_coprime hcop m).eq_of_lt_of_lt hi hj
  subst j
  have h := (antipode (Nat.mul_pos hg (by omega : 0<c)) hn).1
  cases b <;> cases d <;> simp [coord,-Nat.cast_mul,h] at e ⊢

theorem ladder (z : ZMod n) (hn : n = 2*(g*c)) (hg : 0 < g)
    (hcop : Nat.gcd c A = 1) (hc : c=A+B) (hl : 2 ≤ c) :
    Ladder (Eab (g*A) (g*B)) c (twist A) (coord z (g*A) (g*c)) := by
  let F := coord z (g*A) (g*c)
  have hh := (antipode (Nat.mul_pos hg (by omega : 0<c)) hn).2
  have flip (i : ℕ) (d : Bool) : F i (!d) = F i d + ↑(g*c) := by
    cases d <;> simp [F,coord,add_assoc,hh,-Nat.cast_mul]
  have left (i : ℕ) (d : Bool) : F i d + ↑(g*A) = F (i+1) d := by
    unfold F coord; rw [Nat.cast_add,Nat.cast_one]; ring
  have right (i : ℕ) (d : Bool) : F (i+1) d + ↑(g*B) = F i (!d) := by
    rw [← left, flip, add_assoc,← Nat.cast_add,← Nat.mul_add,hc]
  have turn (d : Bool) : F c d = F 0 (d ^^ twist A) := by
    have t : (c : ZMod n)*↑(g*A) = if twist A then ↑(g*c) else 0 := by
      rw [← Nat.cast_mul,mul_left_comm,← mul_assoc,Nat.cast_mul,parity hh]
      simp [twist]
    unfold F coord
    rw [t,Nat.cast_zero,zero_mul, add_zero]
    cases d <;> cases twist A <;> simp [add_assoc,hh,-Nat.cast_mul]
  have last (d : Bool) : F (c-1) d + ↑(g*A) = F 0 (d ^^ twist A) := by
    rw [left,show c-1+1=c by omega,turn]
  have back (d : Bool) : F 0 d + ↑(g*B) = F (c-1) (!(d ^^ twist A)) := by
    have t := right (c-1) (d ^^ twist A)
    rw [show c-1+1=c by omega,turn,show (d ^^ twist A ^^ twist A)=d by
      cases d <;> cases twist A <;> rfl] at t
    exact t
  have prev (i : ℕ) (d : Bool) (hi : 0 < i) : F i d + ↑(g*B) = F (i-1) (!d) := by
    have t := right (i-1) d
    rw [show i-1+1=i by omega] at t
    exact t
  change Ladder _ _ _ F
  constructor
  · exact fun u v => coordinate_inj z hn hg hcop u v
  · intro d y; rw [Eab,left,back]
  · intro i d hi _ y; rw [Eab,left,prev i d hi]
  · intro d y; rw [Eab,last,prev _ _ (by omega),show c-1-1=c-2 by omega]

end
end HalfTurn
