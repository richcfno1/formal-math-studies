/- The parity argument is shared with project 104. -/
import Play
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace ThirdTurn
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y : V}

variable {a b n c g A B : ℕ}

/-- Clockwise edges at distances a and b, with no restriction on skipped vertices. -/
def Eab (a b : ℕ) {n : ℕ} (x y : ZMod n) := y=x+a ∨ y=x+b

/-- A P-position in Kotzig's game, with the origin already visited. -/
def Gamma (a b n : ℕ) [NeZero n] := start (Eab a b) (0 : ZMod n)

theorem swap (a b : ℕ) : @Eab a b n = @Eab b a n := by
  funext x y
  exact propext or_comm

theorem pair_invariant {s : Finset (ZMod n)} {x : ZMod n} {T : Type}
    (color : ZMod n → T) {dark light : T} (hd : dark ≠ light)
    (xcol : color x = dark)
    (next : ∀ y z, Eab a b y z → color y = dark → color z = light)
    (reply : ∀ y, color y = light → color (y+a) = dark)
    (closed : ∀ y, color y = light → y ∈ s → y+a ∈ s) :
    P (Eab a b) x s := by
  induction s using strongInductionOn generalizing x with
  | _ s ih =>
    rw [P]
    intro y step avail p
    have h := next x y step xcol
    have m := reply y h
    have d : y+a ≠ y := by intro r; rw [r,h] at m; exact hd m.symm
    rw [P] at p
    apply p (y+a) (.inl rfl) (mem_erase.mpr ⟨d,closed _ h avail⟩)
    refine ih _ (lt_of_le_of_lt (erase_subset _ _) (erase_ssubset avail)) m ?_
    intro z l u
    obtain ⟨_,r,v⟩ := by simpa only [mem_erase] using u
    refine mem_erase.mpr ⟨fun t => r (add_right_cancel t), mem_erase.mpr ⟨?_,closed z l v⟩⟩
    have k := reply z l
    intro t; rw [t,h] at k; exact hd k.symm

theorem pairing [NeZero n] {T : Type} (color : ZMod n → T) {dark light : T}
    (hd : dark ≠ light) (h0 : color 0 = light)
    (next : ∀ y z, Eab a b y z → color y = dark → color z = light)
    (reply : ∀ y, color y = light → color (y+a) = dark) :
    wins (Eab a b) (↑a : ZMod n) (univ.erase 0) := by
  rw [← zero_add (↑a : ZMod n)]
  have ha := reply _ h0
  constructor
  · refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro t; rw [t,h0] at ha; exact hd ha.symm
  refine pair_invariant color hd ha next reply ?_
  intro z l u
  have r := (mem_erase.mp (mem_erase.mp u).2).1
  refine mem_erase.mpr ⟨fun t => r (add_right_cancel t),mem_erase.mpr ⟨?_,mem_univ _⟩⟩
  have k := reply z l
  intro t; rw [t,h0] at k; exact hd k.symm

theorem antipode {k : ℕ} (hk : 0 < k) (hn : n = 2*k) :
    (k : ZMod n) ≠ 0 ∧ (k : ZMod n)+k=0 := by
  constructor
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro t; have := Nat.le_of_dvd hk t; omega
  · rw [← Nat.cast_add, ← two_mul, ← hn, ZMod.natCast_self]

theorem parity {h : ZMod n} (hh : h+h=0) (A : ℕ) :
    h*A = if A%2=1 then h else 0 := by
  have e : h * (↑(A/2) + ↑(A/2) : ZMod n) = 0 := by
    calc
      _ = (h+h) * ↑(A/2) := by ring
      _ = 0 := by rw [hh,zero_mul]
  rw [← Nat.cast_add] at e
  split
  · conv_lhs => rw [show A=A/2+A/2+1 by omega]
    rw [Nat.cast_add,mul_add,e,Nat.cast_one,mul_one,zero_add]
  · conv_lhs => rw [show A=A/2+A/2 by omega]
    exact e

theorem paired [NeZero n] (hn : n=2*(g*c)) (hg : 0<g) (hA : A%2=1) (hB : B%2=1) :
    wins (Eab (g*A) (g*B)) (↑(g*A) : ZMod n) (univ.erase 0) := by
  have dv : 2*g ∣ n := ⟨c,by rw [hn,mul_assoc]⟩
  let ρ := ZMod.castHom dv (ZMod (2*g))
  have h := antipode hg (n:=2*g) rfl
  have u (D : ℕ) (hd : D%2=1) : ρ ↑(g*D) = (g : ZMod (2*g)) := by
    rw [map_natCast,Nat.cast_mul,parity h.2,ite_eq_left_iff]
    simp [hd]
  apply pairing ρ h.1 (map_zero ρ)
  · rintro y z (rfl|rfl) hy
    · rw [map_add,hy,u A hA,h.2]
    · rw [map_add,hy,u B hB,h.2]
  · intro y hy; rw [map_add,hy,u A hA,zero_add]

end
end ThirdTurn
