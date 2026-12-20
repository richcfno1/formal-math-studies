import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting intersections of ordered words with replacement -/

namespace TracePower

open Finset

variable {Ω ι : Type} [DecidableEq ι]

def Closed (T : Finset (Finset ι)) : Prop :=
  ∀ U ∈ T, ∀ V ∈ T, U ∩ V ∈ T

variable [Fintype ι]

def draw (X : Ω → Finset ι) (r : ℕ) (w : Fin r → Ω) : Finset ι :=
  univ.filter fun i => ∀ j, i ∈ X (w j)

theorem mem_draw (X : Ω → Finset ι) (r : ℕ) (w : Fin r → Ω) (i : ι) :
    i ∈ draw X r w ↔ ∀ j, i ∈ X (w j) := by
  simp [draw]

theorem draw_closed (T : Finset (Finset ι)) (hc : Closed T)
    (X : Ω → Finset ι) (hx : ∀ x, X x ∈ T) (r : ℕ) (hr : 0 < r)
    (w : Fin r → Ω) : draw X r w ∈ T := by
  let j₀ : Fin r := ⟨0, hr⟩
  let Y (s : Finset (Fin r)) := (X (w j₀)).filter (fun i => ∀ j ∈ s, i ∈ X (w j))
  have hy (s) : Y s ∈ T := by
    induction s using Finset.induction_on with
    | empty => simpa [Y] using hx (w j₀)
    | @insert j s _ ih =>
      have ht : Y (insert j s) = Y s ∩ X (w j) := by
        ext i
        simp [Y, and_comm, and_left_comm]
      rw [ht]
      exact hc _ ih _ (hx _)
  have h : draw X r w = Y univ := by
    ext i
    rw [mem_draw]
    simp only [Y, mem_filter, mem_univ, forall_const]
    exact ⟨fun hv => ⟨hv j₀,hv⟩,fun hv => hv.2⟩
  exact h ▸ hy univ

variable [Fintype Ω]

theorem draw_count (X : Ω → Finset ι) (r : ℕ) (A : Finset ι) :
    (univ.filter fun w => A ⊆ draw X r w).card =
      (univ.filter fun x => A ⊆ X x).card ^ r := by
  have hs (w : Fin r → Ω) : A ⊆ draw X r w ↔ ∀ j, A ⊆ X (w j) := by
    constructor
    · intro h j i hi
      exact (mem_draw X r w i).mp (h hi) j
    · intro h i hi
      exact (mem_draw X r w i).mpr fun j => h j hi
  let e : {w : Fin r → Ω // A ⊆ draw X r w} ≃ (Fin r → {x : Ω // A ⊆ X x}) :=
    { toFun := fun w j => ⟨w.val j, (hs _).mp w.property j⟩
      invFun := fun w => ⟨fun j => (w j).val, (hs _).mpr fun j => (w j).property⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
    using Fintype.card_congr e

theorem total_size (X : Ω → Finset ι) :
    (∑ x, (X x).card) = ∑ i : ι, (univ.filter fun x => ({i} : Finset ι) ⊆ X x).card := by
  simp only [card_filter, singleton_subset_iff]
  rw [sum_comm (γ := ι)]
  simp

theorem draw_size (X : Ω → Finset ι)
    (hb : ∀ i : ι, 2 * (univ.filter fun x => ({i} : Finset ι) ⊆ X x).card = Fintype.card Ω)
    (r : ℕ) :
    2^r * (∑ w, (1 + (draw X r w).card)) =
      (2^r + Fintype.card ι) * Fintype.card Ω ^ r := by
  rw [sum_add_distrib, total_size, mul_add, add_mul]
  simp only [sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, draw_count, mul_sum, ← mul_pow, hb]
  simp [mul_pow]

end TracePower
