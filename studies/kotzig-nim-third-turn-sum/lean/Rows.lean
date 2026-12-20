import Mathlib.Tactic.LinearCombination
import Opening
import Pairing

namespace ThirdTurn
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

variable {n g c A B h : ℕ}

def offset (h : ℕ) (r : Hue) : ZMod n := ↑(r.val*h)

theorem offset_nat (hn : n=3*h) (r : ℕ) :
    offset (n:=n) h (r:Hue) = (r : ZMod n) * ↑h := by
  rw [offset, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff,hn]
  apply Nat.ModEq.mul_right'
  rw [ZMod.val_natCast]
  exact Nat.mod_mod _ _

theorem offset_inj (hn : n=3*h) (hh : 0 < h) {r t : Hue}
    (e : offset (n:=n) h r = offset h t) : r=t := by
  rw [offset,offset, ZMod.natCast_eq_natCast_iff, hn,
    Nat.mul_comm r.val h,Nat.mul_comm t.val h,Nat.mul_comm 3 h] at e
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.mul_left_cancel' hh.ne' e)
  simpa [Hue] using h'

theorem offset_add (hn : n=3*h) (r t : Hue) :
    offset (n:=n) h (r+t) = offset h r + offset h t := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r,← ZMod.natCast_zmod_val t,
    ← Nat.cast_add,offset_nat hn]
  simp [offset,add_mul]

theorem offset_sub (hn : n=3*h) (r t : Hue) :
    offset (n:=n) h (r-t) = offset h r - offset h t := by
  rw [eq_sub_iff_add_eq,← offset_add hn,sub_add_cancel]

theorem offset_one (n h : ℕ) : offset (n:=n) h 1 = ↑h := by
  rw [offset, show (1:Hue).val=1 by decide, Nat.one_mul]

theorem offset_zero (n h : ℕ) : offset (n:=n) h 0 = 0 := by simp [offset]

def coord (a h i : ℕ) (r : Hue) : ZMod n :=
  (i : ZMod n) * ((a : ZMod n)+(h : ZMod n)) - offset h r

theorem origin (n a h : ℕ) : coord (n:=n) a h 0 0 = 0 := by
  simp [coord,offset_zero]

theorem first_vertex (n a h : ℕ) : coord (n:=n) a h 1 1 = ↑a := by
  simp [coord,offset_one]

theorem belt_inj (hn : n=3*(g*c)) (hg : 0 < g) (hcop : Nat.gcd c A = 1)
    {i j : ℕ} {r t : Hue} (hi : i<c) (hj : j<c)
    (he : coord (n:=n) (g*A) (g*c) i r = coord (n:=n) (g*A) (g*c) j t) : i=j ∧ r=t := by
  have dv : g*c ∣ n := ⟨3,by rw [hn,mul_comm]⟩
  let ρ := ZMod.castHom dv (ZMod (g*c))
  have f (x : ℕ) (q : Hue) :
      ρ (coord (g*A) (g*c) x q) = ↑(g*(A*x)) := by
    have z : ρ ↑(g*c) = 0 := by rw [map_natCast, ZMod.natCast_self]
    have zero : ρ (offset (g*c) q) = 0 := by rw [offset,Nat.cast_mul,map_mul,z,mul_zero]
    rw [coord,map_sub,map_mul,map_add,z,zero]
    simp; ring
  have m := congrArg ρ he
  rw [f,f] at m
  have l := Nat.ModEq.mul_left_cancel' hg.ne' ((ZMod.natCast_eq_natCast_iff _ _ _).mp m)
  have ij := (Nat.ModEq.cancel_left_of_coprime hcop l).eq_of_lt_of_lt hi hj
  subst j
  rw [coord,coord,sub_right_inj] at he
  exact ⟨rfl,offset_inj hn (Nat.mul_pos hg (by omega)) he⟩

def twist (A B : ℕ) : Hue := (A:Hue) - (B:Hue)

theorem twist_alt (hc : c=A+B) :
    twist A B = 0 - ((A+c:ℕ):Hue) := by
  have z : ∀ r : Hue, r+r+r = 0 := by decide
  rw [twist,hc,Nat.cast_add,Nat.cast_add]
  linear_combination (z A)

theorem twist_swap (A B : ℕ) : twist B A = -twist A B := by
  rw [twist,twist,neg_sub]

theorem seam (hn : n=3*(g*c)) (hc : c=A+B) (r : Hue) :
    coord (n:=n) (g*A) (g*c) c r =
    coord (n:=n) (g*A) (g*c) 0 (r + twist A B) := by
  rw [coord,coord,offset_add hn,twist_alt hc,offset_sub hn,
    offset_zero,offset_nat hn,Nat.cast_add,Nat.cast_zero,Nat.cast_mul,Nat.cast_mul]
  ring

theorem forward_add (hn : n=3*(g*c)) (i : ℕ) (r : Hue) :
    coord (n:=n) (g*A) (g*c) i r + ↑(g*A) = coord (n:=n) (g*A) (g*c) (i+1) (r+1) := by
  rw [coord,coord,offset_add hn, offset_one, Nat.cast_add,Nat.cast_one]
  ring

theorem triple_zero (hn : n=3*(g*c)) : 3*(g:ZMod n)*c=0 := by
  rw [mul_assoc,← Nat.cast_mul,show (3:ZMod n)=(↑(3:ℕ):ZMod n) by norm_num,
    ← Nat.cast_mul,← hn,ZMod.natCast_self]

theorem backward_add (hn : n=3*(g*c)) (hc : c=A+B) (i : ℕ) (r : Hue) :
    coord (n:=n) (g*A) (g*c) (i+1) r + ↑(g*B) = coord (n:=n) (g*A) (g*c) i (r+1) := by
  have h := triple_zero hn
  rw [coord,coord,offset_add hn,offset_one,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have e : (c:ZMod n)=(A:ZMod n)+(B:ZMod n) := by rw [hc,Nat.cast_add]
  rw [e] at h ⊢
  linear_combination h

theorem reverse_coord (hn : n=3*(g*c)) (hc : c=A+B)
    (i : ℕ) (hi : i ≤ c) (r : Hue) :
    coord (n:=n) (g*B) (g*c) (c-i) r =
      coord (n:=n) (g*A) (g*c) i (r - twist A B) := by
  have h := triple_zero hn
  rw [coord,coord,Nat.cast_sub hi, offset_sub hn, twist_alt hc, offset_sub hn,
    offset_zero,offset_nat hn,Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have e : (c:ZMod n)=(A:ZMod n)+(B:ZMod n) := by rw [hc,Nat.cast_add]
  rw [e] at h ⊢
  linear_combination ((A:ZMod n)+(B:ZMod n)-(i:ZMod n)) * h

theorem belt (hn : n=3*(g*c)) (hg : 0 < g) (hcop : Nat.gcd c A=1) (hc : c=A+B) :
    Belt (@Eab (g*A) (g*B) n) c (twist A B) (coord (g*A) (g*c)) := by
  refine ⟨belt_inj hn hg hcop,seam hn hc,?_,?_,?_,?_⟩
  · intro i _ r
    exact Or.inl (forward_add hn i r).symm
  · intro i _ r
    exact Or.inr (backward_add hn hc i r).symm
  · intro i hi r x
    have ha := forward_add (A:=A) hn 0 (r + twist A B)
    rw [← seam hn hc] at ha
    have hb := backward_add hn hc i r
    rw [hi] at hb
    rw [Eab,ha,hb]
    exact or_comm
  · intro i _ r x
    rw [Eab,forward_add hn,backward_add hn hc]
    exact or_comm

theorem circuit (hn : n=3*(g*c)) (hg : 0 < g) (hcop : Nat.Coprime A B) (hc : c=A+B) :
    Circuit (@Eab (g*A) (g*B) n) c (twist A B)
      (coord (g*A) (g*c)) (coord (g*B) (g*c)) := by
  have p : Nat.gcd c A = 1 := by rw [hc,Nat.gcd_self_add_left,hcop.symm.gcd_eq_one]
  have q : Nat.gcd c B = 1 := by rw [hc,Nat.gcd_add_self_left,hcop.gcd_eq_one]
  refine ⟨belt hn hg p hc,?_,?_,reverse_coord hn hc,?_⟩
  · rw [swap,←twist_swap]
    exact belt hn hg q (by omega)
  · intro r; simp [coord]
  · intro r x
    have hb := forward_add (A:=B) hn 0 r
    have same : coord (n:=n) (g*B) (g*c) 0 r = coord (n:=n) (g*A) (g*c) 0 r := by
      simp [coord]
    rw [same] at hb
    rw [Eab,forward_add hn,hb]

end
end ThirdTurn
