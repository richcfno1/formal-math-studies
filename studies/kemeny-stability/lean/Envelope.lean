import Profile
import Weighted
import Mathlib.Algebra.Order.Group.Abs

/-!
The sharp envelope is formulated with explicit quantifiers over all
irreducible laws at a fixed Kemeny constant. The two losses use the same
tour in the upper estimate.
-/
namespace Kemeny
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {x b : ℝ} {n : ℕ}

def rowTV (P : V → V → ℝ) (f : V → V) (i : V) : ℝ :=
  (∑ j, |P i j - if f i = j then 1 else 0|) / 2

theorem rowTV_eq (hp : Law P) (f : V → V) (i : V) :
    rowTV P f i = 1 - P i (f i) := by
  have he : ∑ j ∈ univ.erase (f i), |P i j - if f i = j then 1 else 0| = 1 - P i (f i) := by
    rw [← hp.2 i, ← sum_erase_eq_sub (f := P i) (mem_univ _)]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1), sub_zero, abs_of_nonneg (hp.1 i j)]
  rw [rowTV, ← add_sum_erase _ _ (mem_univ (f i)), he, ite_eq_left rfl,
    abs_of_nonpos (sub_nonpos.mpr (entry_le hp _ _))]
  ring

/-- Joint upper estimate in terms of the characteristic coefficient ratio. -/
theorem stability (hp : Law P) (hi : Irreducible P) (hn : 2 ≤ Fintype.card V)
    (he : 2 * constant P - (Fintype.card V - 1 : ℝ) = x) (hx : x < 1) :
    0 ≤ x ∧ ∃ f, Tour f ∧ (∀ i, 0 < P i (f i)) ∧
      odds P f ≤ Fintype.card V * x / ((Fintype.card V - 1 : ℝ) * (1 - x)) ∧
      ∀ i, rowTV P f i ≤ radius (Fintype.card V) x := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hd := hi.oneMass_pos hp
  rw [← excess_eq hp] at he
  subst x
  obtain ⟨f,hf,ho,ht⟩ := simultaneous hp hd hx hn
  exact ⟨excess_nonneg hp hd, f, (mem_supported.mp hf).1, step_pos hp hf, ho,
    fun i => (rowTV_eq hp f i).trans_le (ht i)⟩

/-- A real number bounds the best uniform tour error on the whole level
set if and only if it is at least the displayed radius. -/
theorem minimax_tv (hn : 2 ≤ n) (hx0 : 0 ≤ x) (hx : x < 1) :
    (∀ P : Fin n → Fin n → ℝ, Law P → Irreducible P →
      2 * constant P - (n - 1 : ℝ) = x →
      ∃ f, Tour f ∧ ∀ i, rowTV P f i ≤ b) ↔ radius n x ≤ b := by
  constructor
  · intro h
    obtain ⟨P,hp,hi,he,hlo,_⟩ := sharp_profile n hn hx0 hx
    obtain ⟨f,hf,hu⟩ := h P hp hi he
    obtain ⟨i,hl⟩ := hlo f hf
    rw [← rowTV_eq hp] at hl
    exact hl.trans (hu i)
  · intro hb P hp hi he
    obtain ⟨_,f,hf,_,_,hu⟩ := stability hp hi (by simpa) (by simpa using he) hx
    rw [Fintype.card_fin] at hu
    exact ⟨f,hf,fun i => (hu i).trans hb⟩

/-- The odds objective is restricted to positive tours to exclude division by zero. -/
theorem minimax_odds (hn : 2 ≤ n) (hx0 : 0 ≤ x) (hx : x < 1) :
    (∀ P : Fin n → Fin n → ℝ, Law P → Irreducible P →
      2 * constant P - (n - 1 : ℝ) = x →
      ∃ f, Tour f ∧ (∀ i, 0 < P i (f i)) ∧ odds P f ≤ b) ↔
      n * x / ((n - 1 : ℝ) * (1 - x)) ≤ b := by
  constructor
  · intro h
    obtain ⟨P,hp,hi,he,_,hlo⟩ := sharp_profile n hn hx0 hx
    obtain ⟨f,hf,hw,hu⟩ := h P hp hi he
    have hs : f ∈ supported P := mem_supported.mpr ⟨hf, prod_pos fun i _ => hw i⟩
    exact le_trans ((div_le_iff₀ (price_pos hn hx)).mpr (hlo f hs)) hu
  · intro hb P hp hi he
    obtain ⟨_,f,hf,hw,hu,_⟩ := stability hp hi (by simpa) (by simpa using he) hx
    rw [Fintype.card_fin] at hu
    exact ⟨f,hf,hw,hu.trans hb⟩

end
end Kemeny
