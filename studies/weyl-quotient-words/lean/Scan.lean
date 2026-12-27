import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring


/-! Words are lists in order of action. A left multiplication extends the list at its end. -/

namespace WeylWalk

inductive Step
  | U | D
  deriving DecidableEq

open Step
abbrev Word := List Step

def flip : Step → Step
  | U => D
  | D => U

def dual (w : Word) := (w.map flip).reverse

theorem dual_dual (w : Word) : dual (dual w) = w := by
  have h : flip ∘ flip = id := by funext i; cases i <;> rfl
  simp [dual, List.map_reverse, h]

def next : Step → ℕ → ℕ
  | U, i => i + 1
  | D, i => i - 1

/-- A wall N = 0 means no upper barrier. Larger walls are multiples of p. -/
def weight (N : ℕ) : Step → ℕ → ℕ
  | U, i => if N ∣ i+1 then 0 else 1
  | D, i => i

def target : Word → ℕ → ℕ
  | [], i => i
  | s :: w, i => target w (next s i)

def gain (N : ℕ) : Word → ℕ → ℕ
  | [], _ => 1
  | s :: w, i => weight N s i * gain N w (next s i)

def Alive (p N : ℕ) (w : Word) (i : ℕ) : Prop := ¬ p ∣ gain N w i

def Agree (p N : ℕ) (w v : Word) (i : ℕ) : Prop :=
  Nat.ModEq p (gain N w i) (gain N v i) ∧ (Alive p N w i → target w i = target v i)

def Tests (p N : ℕ) (w v : Word) : Prop := ∀ i < p, Agree p N w v i

theorem target_append (w v : Word) (i : ℕ) :
    target (w ++ v) i = target v (target w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih => exact ih _

theorem gain_append (N : ℕ) (w v : Word) (i : ℕ) :
    gain N (w ++ v) i = gain N w i * gain N v (target w i) := by
  induction w generalizing i with
  | nil => simp [gain,target]
  | cons s w ih => rw [List.cons_append,gain,ih,gain,target,mul_assoc]

variable {p N : ℕ} {w v : Word} {i : ℕ}

theorem alive_cons (hp : p.Prime) {s : Step} :
    Alive p N (s :: w) i ↔ ¬p ∣ weight N s i ∧ Alive p N w (next s i) := by
  simp only [Alive,gain,hp.dvd_mul,not_or]

theorem alive_append (hp : p.Prime) :
    Alive p N (w ++ v) i ↔ Alive p N w i ∧ Alive p N v (target w i) := by
  simp only [Alive,gain_append,hp.dvd_mul,not_or]

theorem agree_live (h : Agree p N w v i) : Alive p N w i ↔ Alive p N v i := by
  unfold Alive
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,h.1]

theorem agree_dead (hw : ¬Alive p N w i) (hv : ¬Alive p N v i) : Agree p N w v i := by
  rw [Alive, not_not] at hw hv
  exact ⟨show gain N w i % p = gain N v i % p by
    rw [Nat.mod_eq_zero_of_dvd hw,Nat.mod_eq_zero_of_dvd hv], fun h => (h hw).elim⟩

section Semantics
variable {R : Type} [Ring R]

def operator (u d : R) : Step → R
  | U => u
  | D => d

def act (u d : R) : Word → R
  | [] => 1
  | s :: w => act u d w * operator u d s

theorem act_append (u d : R) (w v : Word) :
    act u d (w ++ v) = act u d v * act u d w := by
  induction w with
  | nil => simp [act]
  | cons s w ih => rw [List.cons_append,act,ih,act,mul_assoc]

/-- The universal equality in the algebra with the indicated two-generator presentation.
A zero parameter omits the corresponding relation. -/
def Same (K : Type) [Field K] (A B : ℕ) (w v : Word) : Prop :=
  ∀ (T : Type) [Ring T] [Algebra K T] (u d : T), d*u = u*d + 1 →
    (A ≠ 0 → u^A = 0) → (B ≠ 0 → d^B = 0) → act u d w = act u d v

open MulOpposite

theorem dual_act (u d : R) (w : Word) :
    act (op d) (op u) (dual w) = op (act u d w) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [act, op_mul, show dual (s :: w) = dual w ++ [flip s] by simp [dual],
      act_append,ih]
    cases s <;> simp [act,operator,flip]

theorem swap_same {K : Type} [Field K] (h : Same K N p w v) : Same K p N (dual w) (dual v) := by
  intro R _ _ u d e hU hD
  apply op_injective
  rw [← dual_act, ← dual_act, dual_dual, dual_dual]
  apply h
  · rw [← op_mul, ← op_mul, e]
    rfl
  · intro hn
    rw [← op_pow, hD hn]; rfl
  · intro hn
    rw [← op_pow, hU hn]; rfl

end Semantics
end WeylWalk
