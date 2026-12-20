import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kaprekar
open Finset


/-- Least significant digit first, with zero padding. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => x%5 :: digits n (x/5)

def val : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 5 * val xs

def valid (l : List ℕ) := ∀ d ∈ l, d < 5

structure Index where
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  d4 : ℕ
  deriving DecidableEq

def Index.size (k : Index) := k.d0 + k.d1 + k.d2 + k.d3 + k.d4
def Index.regular (k : Index) : Prop :=
  0 < k.d0 ∧ 0 < k.d1 ∧ 0 < k.d2 ∧ 0 < k.d3 ∧ 0 < k.d4 ∧ k.d0 < k.d4
def Index.primitive (k : Index) : Prop := k.regular ∧ k.d0 = 1

def histogram (l : List ℕ) : Index :=
  ⟨l.count 0, l.count 1, l.count 2, l.count 3, l.count 4⟩
def idx (n x : ℕ) := histogram (digits n x)

open List in
def Index.down (k : Index) : List ℕ :=
  replicate k.d0 0 ++ replicate k.d1 1 ++ replicate k.d2 2 ++
  replicate k.d3 3 ++ replicate k.d4 4

def Index.delta (k : Index) := val k.down - val k.down.reverse
def T (n x : ℕ) := (idx n x).delta

variable {l : List ℕ} {x n : ℕ} {k : Index}

theorem digits_length (n x : ℕ) : (digits n x).length = n := by
  induction n generalizing x <;> simp_all [digits]

theorem digits_valid (n x : ℕ) : valid (digits n x) := by
  induction n generalizing x with
  | zero => simp [digits,valid]
  | succ n ih =>
    rw [digits]
    intro d h
    rcases List.mem_cons.mp h with rfl|u
    · omega
    exact ih _ _ u

theorem val_bound (h : valid l) : val l < 5^l.length := by
  induction l with
  | nil => simp [val]
  | cons d ds ih =>
    have t := h d (by simp)
    have w := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    rw [val,List.length_cons,pow_succ]
    omega

theorem digits_val (h : valid l) : digits l.length (val l) = l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    have t := h d (by simp)
    rw [List.length_cons,val,digits,show (d+5*val ds)%5=d by omega,
      show (d+5*val ds)/5=val ds by omega,ih (fun _ e => h _ (List.mem_cons_of_mem _ e))]

theorem val_digits (h : x < 5^n) : val (digits n x) = x := by
  induction n generalizing x with
  | zero => simp at h; simp [digits,val,h]
  | succ n ih =>
    rw [pow_succ] at h
    rw [digits,val,ih (by omega : x/5 < 5^n)]
    omega

theorem down_length (k : Index) : k.down.length = k.size := by simp [Index.down,Index.size,add_assoc]

theorem down_valid (k : Index) : valid k.down := by
  intro d h
  simp [Index.down,List.mem_replicate] at h
  omega

theorem down_counts (k : Index) : histogram k.down = k := by
  simp [histogram,Index.down,List.count_replicate]

theorem idx_size (n x : ℕ) : (idx n x).size = n := by
  have t : ∀ l : List ℕ, valid l → (histogram l).size = l.length := by
    intro l h
    induction l with
    | nil => rfl
    | cons d ds ih =>
      have u := h d (by simp)
      specialize ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
      unfold histogram Index.size at *
      rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        simp at * <;> omega
  rw [idx,t _ (digits_valid _ _),digits_length]

theorem delta_bound (k : Index) : k.delta < 5^k.size := by
  have t := val_bound (down_valid k)
  rw [down_length] at t
  exact lt_of_le_of_lt (Nat.sub_le _ _) t

theorem T_bound (n x : ℕ) : T n x < 5^n := by
  simpa only [T,idx_size] using delta_bound (idx n x)

end Kaprekar
