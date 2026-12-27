import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Weighted ray registers on the causal lattice. The gain is attached
to one time step. Repeating a channel records successive moments. -/
namespace RayMask

abbrev Point := ℕ × ℤ
abbrev Grid := ℕ → ℤ → ℚ
abbrev Channel := ℤ × ℚ

def diff (d : Channel) (F : Grid) : Grid
  | 0,y => F 0 y
  | n+1,y => F (n+1) y - d.2 * F n (y-d.1)

def scan (d : Channel) (F : Grid) : Grid
  | 0,y => F 0 y
  | n+1,y => F (n+1) y + d.2 * scan d F n (y-d.1)

def weave : List Channel → Grid → Grid
  | [],F => F
  | d::l,F => diff d (weave l F)

def sweep : List Channel → Grid → Grid
  | [],F => F
  | d::l,F => sweep l (scan d F)

def Active (l : List Channel) := ∀ d ∈ l, d.2 ≠ 0
def Ends (N : ℕ) (F : Grid) := ∀ n, N < n → ∀ y, F n y = 0
def RightBounded (F : Grid) := ∀ n, ∃ c : ℤ, ∀ y, F n y ≠ 0 → y ≤ c

/-- A packet consists of registers in series. Only their final rows
at time N are measured. -/
def Silent (N : ℕ) : List Channel → Grid → Prop
  | [],_ => True
  | d::l,F => (∀ y, scan d F N y = 0) ∧ Silent N l (scan d F)

variable {N : ℕ} {F G : Grid} {d e : Channel} {l k : List Channel}

theorem parts (h : Active (d::l)) : d.2 ≠ 0 ∧ Active l :=
  ⟨h _ List.mem_cons_self,fun _ he => h _ (List.mem_cons_of_mem _ he)⟩

theorem scan_diff (d : Channel) (F : Grid) : scan d (diff d F) = F := by
  funext n y
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [scan,diff,ih,sub_add_cancel]

theorem diff_scan (d : Channel) (F : Grid) : diff d (scan d F) = F := by
  funext n y
  cases n with
  | zero => rfl
  | succ n => rw [diff,scan,add_sub_cancel_right]

theorem sweep_weave (l : List Channel) (F : Grid) : sweep l (weave l F) = F := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [weave,sweep,scan_diff,ih]

theorem weave_sweep (l : List Channel) (F : Grid) : weave l (sweep l F) = F := by
  induction l generalizing F with
  | nil => rfl
  | cons d l ih => rw [weave,sweep,ih,diff_scan]

theorem diff_comm (d e : Channel) (F : Grid) : diff d (diff e F) = diff e (diff d F) := by
  funext n y
  match n with
  | 0 => rfl
  | 1 => simp only [diff]; ring
  | n+2 =>
    simp only [diff]
    rw [sub_right_comm y d.1 e.1]
    ring

theorem scan_comm (d e : Channel) (F : Grid) : scan d (scan e F) = scan e (scan d F) := by
  have inj (a : Channel) := Function.LeftInverse.injective (g := scan a) (f := diff a) (scan_diff a)
  apply inj e
  apply inj d
  rw [diff_comm d e,diff_scan,diff_scan,diff_scan,diff_scan]

theorem pass (d : Channel) (l : List Channel) (F : Grid) :
    scan d (sweep l F) = sweep l (scan d F) := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih => rw [sweep,ih,scan_comm,sweep]

theorem sweep_append (l k : List Channel) (F : Grid) :
    sweep (l++k) F = sweep k (sweep l F) := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih => rw [List.cons_append,sweep,sweep,ih]

theorem scan_bounded (h : RightBounded F) (d : Channel) : RightBounded (scan d F) := by
  intro n
  induction n with
  | zero => exact h 0
  | succ n ih =>
    obtain ⟨a,ha⟩ := h (n+1)
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a (b+d.1),?_⟩
    intro y hy
    by_contra hm
    rw [scan, show F (n+1) y = 0 from by_contra fun hx => by have := ha y hx; omega,
        show scan d F n (y-d.1) = 0 from by_contra fun hx => by have := hb _ hx; omega] at hy
    simp at hy

theorem sweep_bounded (h : RightBounded F) (l : List Channel) : RightBounded (sweep l F) := by
  induction l generalizing F with
  | nil => exact h
  | cons d l ih => exact ih (scan_bounded h d)

end RayMask
