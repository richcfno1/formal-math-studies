import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.Permutation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace Up
open Polynomial Finset

open scoped Classical

/-- A permutation stored from right to left. Its letters are distinct natural numbers. -/
def Uses (S : Finset ℕ) (w : List ℕ) : Prop := w.Nodup ∧ w.toFinset = S

/-- The bit in position i from the right records the corresponding ascent. -/
def Matches (w : List ℕ) (b : ℕ → Prop) : Prop :=
  ∀ i, ∀ h : i + 1 < w.length, w[i+1] < w[i] ↔ b i

def perms (S : Finset ℕ) (b : ℕ → Prop) :=
  ((S.sort (· ≤ ·)).permutations.toFinset.filter (fun w => Matches w b))

def IsUp (k : ℕ) (P : ℝ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → k < 2^(n-1) →
    P.eval (n : ℝ) = ((perms (range n) (fun i => k.testBit i = true)).card : ℝ)

def TwoZeros (k : ℕ) : Prop := ∃ i j t, i < j ∧ j < t ∧
  k.testBit t = true ∧ k.testBit j = false ∧ k.testBit i = false

def First : Prop := ∀ k P, IsUp k P → ∀ x : ℝ, P.eval x = 0 → ∃ q : ℚ, x = q

def Second : Prop := ∀ k P, 0 < k → IsUp k P → (P.Splits ↔ ¬ TwoZeros k)

variable {S T : Finset ℕ} {w u : List ℕ} {b : ℕ → Prop}

theorem Uses.length (h : Uses S w) : w.length = S.card := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

theorem Uses.mem (h : Uses S w) (x : ℕ) : x ∈ w ↔ x ∈ S := by
  rw [← h.2, List.mem_toFinset]

theorem mem_perms : w ∈ perms S b ↔ Uses S w ∧ Matches w b := by
  simp only [perms, mem_filter, List.mem_toFinset, List.mem_permutations]
  apply and_congr_left
  intro _
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (sort_nodup _ _), by ext x; simp [h.mem_iff]⟩
  · intro h
    apply (List.perm_ext_iff_of_nodup h.1 (sort_nodup _ _)).mpr
    simp [h.mem]

theorem uses_sort (S : Finset ℕ) : Uses S (S.sort (· ≤ ·)) :=
  ⟨sort_nodup _ _, sort_toFinset _ _⟩

theorem Uses.split (h : Uses S (w ++ u)) :
    w.Nodup ∧ w.toFinset ⊆ S ∧ Uses (S \ w.toFinset) u := by
  obtain ⟨a,b,c⟩ := List.nodup_append.mp h.1
  refine ⟨a, ?_, b, ?_⟩
  · intro x hx
    exact (h.mem _).mp (List.mem_append_left _ (List.mem_toFinset.mp hx))
  · ext x
    simp only [mem_sdiff, List.mem_toFinset, ← h.mem, List.mem_append]
    exact ⟨fun hu => ⟨Or.inr hu,fun hw => c x hw x hu rfl⟩,fun e => e.1.resolve_left e.2⟩

theorem Uses.join (h : Uses T w) (g : Uses (S \ T) u) (e : T ⊆ S) :
    Uses S (w ++ u) := by
  refine ⟨List.nodup_append.mpr ⟨h.1,g.1,?_⟩, ?_⟩
  · rintro x hx _ hy rfl
    exact (mem_sdiff.mp ((g.mem _).mp hy)).2 ((h.mem _).mp hx)
  · ext x
    simp only [List.mem_toFinset, List.mem_append, h.mem, g.mem, mem_sdiff]
    exact ⟨fun o => o.elim (@e x) And.left, fun hx =>
      or_iff_not_imp_left.mpr (fun n => ⟨hx,n⟩)⟩
end Up
