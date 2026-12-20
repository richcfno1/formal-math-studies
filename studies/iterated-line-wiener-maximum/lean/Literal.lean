import Maximum
import Mathlib.Data.Fintype.EquivFin

/-! An independent unordered-pair expression for the objective. -/
namespace Ratio
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

def code (V : Type) [Fintype V] : V → ℕ := fun v => (Fintype.equivFin V v).val

def unordered (G : Graph V) (label : V → ℕ) : ℕ :=
  ∑ x ∈ vertices G, ∑ y ∈ (vertices G).filter (fun y => label x < label y), d G x y

theorem mass_twice (G : Graph V) (label : V → ℕ) (inj : Function.Injective label) :
    mass G = 2 * unordered G label := by
  let f (x y : V) := if label x < label y then d G x y else 0
  have split (x y : V) : d G x y = f x y + f y x := by
    unfold f
    rcases lt_trichotomy (label x) (label y) with h | h | h
    · simp [h,not_lt.mpr h.le]
    · rw [inj h]; simp [d_self]
    · simp [h,not_lt.mpr h.le,d_symm G y x]
  have u : unordered G label = ∑ x ∈ vertices G, ∑ y ∈ vertices G, f x y :=
    sum_congr rfl (fun _ _ => sum_filter _ _)
  rw [u,two_mul,mass]
  calc
    _ = ∑ x ∈ vertices G, ∑ y ∈ vertices G, (f x y + f y x) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => split x y
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun x y => f y x)]

theorem W_unordered (G : Graph V) (label : V → ℕ) (inj : Function.Injective label) :
    W G = (unordered G label : ℚ) := by
  rw [W,mass_twice G label inj]
  push_cast
  ring

def literal : ℕ → {V : Type} → [Fintype V] → Graph V → ℕ
  | 0, V, _, G => unordered G (code V)
  | k+1, _, _, G => literal k (line G)

theorem iter_literal (k : ℕ) (G : Graph V) : iterW k G = (literal k G : ℚ) := by
  induction k generalizing V with
  | zero =>
    exact W_unordered G (code V) (fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h))
  | succ k ih => exact ih (line G)

theorem ratio_literal (k : ℕ) (G : Graph V) :
    R k G = (literal k G : ℚ) / literal 0 G := by
  change iterW k G / iterW 0 G = _
  rw [iter_literal,iter_literal]

theorem exact_result (k : ℕ) (hk : 1 ≤ k) (size : 3 ≤ Fintype.card V)
    (G : Graph V) (a : Full G) (s : Connected G) :
    (literal k G : ℚ) / literal 0 G ≤ (literal k (complete V) : ℚ) / literal 0 (complete V) ∧
    ((literal k G : ℚ) / literal 0 G = (literal k (complete V) : ℚ) / literal 0 (complete V) ↔
      ∀ u v, u ≠ v → G.adj u v) := by
  rw [← ratio_literal,← ratio_literal]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact ratio_bound l a s size

end
end Ratio
