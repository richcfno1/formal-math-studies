import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound for the entropy of a union

Each ordered pair of distinct blocks gives a rectangle of input pairs.
Inside a rectangle each possible union occurs on at most a fraction
1 / Q of the inputs. We lower-bound the sum of global surprisals on
each rectangle by the tangent inequality for the logarithm. Disjointness
then lets us add the bounds and discard the remaining input pairs.
-/

namespace Capped
open Finset

variable {I : Type} [DecidableEq I]

/-- Number of ordered input pairs in a set of pairs giving a specified union. -/
def unionCount (D : Finset (Finset I × Finset I)) (z : Finset I) : ℕ :=
  (D.filter fun p => p.1 ∪ p.2 = z).card

/-- Probability of a union under two independent uniform draws from F. -/
noncomputable def unionMass (F : Finset (Finset I)) (z : Finset I) : ℝ :=
  (unionCount (F ×ˢ F) z : ℝ) / (F.card : ℝ)^2

/-- Shannon entropy in nats. As usual a zero mass contributes zero.
For the empty family the definition gives zero. -/
noncomputable def unionEntropy {I : Type} [Fintype I] [DecidableEq I]
    (F : Finset (Finset I)) : ℝ :=
  ∑ z, unionMass F z * (-Real.log (unionMass F z))

theorem sum_count [Fintype I] (D : Finset (Finset I × Finset I)) :
    ∑ z, (unionCount D z : ℝ) = D.card := by
  rw [← Nat.cast_sum]
  unfold unionCount
  rw [sum_card_fiberwise_eq_card_filter D univ (fun p => p.1 ∪ p.2)]
  simp

theorem sum_mass [Fintype I] (F : Finset (Finset I)) (hF : 0 < F.card) :
    ∑ z, unionMass F z = 1 := by
  have hn : (F.card : ℝ)^2 ≠ 0 := by positivity
  simp only [unionMass, div_eq_mul_inv, ← sum_mul, sum_count, card_product, Nat.cast_mul]
  rw [← sq, mul_inv_cancel₀ hn]

theorem surprisal_nonneg (F : Finset (Finset I)) (hF : 0 < F.card) (z : Finset I) :
    0 ≤ -Real.log (unionMass F z) := by
  apply neg_nonneg.mpr
  unfold unionMass
  apply Real.log_nonpos (by positivity)
  apply (div_le_one (by positivity)).mpr
  have h : unionCount (F ×ˢ F) z ≤ (F ×ˢ F).card := card_le_card (filter_subset _ _)
  rw [card_product] at h
  rw [sq]
  exact_mod_cast h

theorem tangent {a p M q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 < q)
    (hc : a * q ≤ M) (hs : 0 < a → 0 < p) :
    a * Real.log q + a ≤ a * (-Real.log p) + M * p := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using mul_nonneg (show 0 ≤ M by simpa using hc) hp
  have hpos := hs h
  have ht := Real.log_le_sub_one_of_pos (mul_pos hq hpos)
  rw [Real.log_mul hq.ne' hpos.ne'] at ht
  linarith only [mul_le_mul_of_nonneg_left ht ha, mul_le_mul_of_nonneg_right hc hp]

theorem rectangle_lower [Fintype I]
    (F : Finset (Finset I)) (hF : 0 < F.card) (D : Finset (Finset I × Finset I))
    (hD : D ⊆ F ×ˢ F) (Q : ℕ) (hq : 0 < Q)
    (hf : ∀ z, unionCount D z * Q ≤ D.card) :
    D.card * Real.log Q ≤ ∑ z, (unionCount D z : ℝ) * (-Real.log (unionMass F z)) := by
  have h (z : Finset I) :
      (unionCount D z : ℝ) * Real.log Q + unionCount D z ≤
        (unionCount D z : ℝ) * (-Real.log (unionMass F z)) + D.card * unionMass F z := by
    apply tangent (Nat.cast_nonneg _) (by unfold unionMass; positivity)
      (Nat.cast_pos.mpr hq) (by exact_mod_cast hf z)
    intro hz
    have hle : unionCount D z ≤ unionCount (F ×ˢ F) z :=
      card_le_card (filter_subset_filter _ hD)
    exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.cast_pos.mp hz) hle)) (by positivity)
  have H := sum_le_sum (s := univ) (fun z _ => h z)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_count,
    sum_mass F hF, mul_one] at H
  exact le_of_add_le_add_right H

theorem disjoint_count {J : Type} [Fintype J] [DecidableEq J]
    (F : Finset (Finset I)) (B : J → Finset (Finset I))
    (hs : ∀ j, B j ⊆ F) (hd : ∀ j k, j ≠ k → Disjoint (B j) (B k)) (z : Finset I) :
    ∑ t ∈ (univ : Finset J).offDiag, (unionCount (B t.1 ×ˢ B t.2) z : ℝ) ≤
      unionCount (F ×ˢ F) z := by
  let E (t : J × J) := (B t.1 ×ˢ B t.2).filter fun p => p.1 ∪ p.2 = z
  let S := (univ : Finset J).offDiag
  have hd' : (↑S : Set (J × J)).PairwiseDisjoint E := by
    intro t _ u _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).1
    apply hne
    exact Prod.ext
      (Classical.byContradiction fun h => disjoint_left.mp (hd t.1 u.1 h) hx₁ hy₁)
      (Classical.byContradiction fun h => disjoint_left.mp (hd t.2 u.2 h) hx₂ hy₂)
  have hsub : S.biUnion E ⊆ (F ×ˢ F).filter (fun p => p.1 ∪ p.2 = z) := by
    intro p hp
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hp
    exact filter_subset_filter _ (product_subset_product (hs t.1) (hs t.2)) ht
  have h := card_le_card hsub
  rw [card_biUnion hd'] at h
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr h

/-- A bound on the number of pairs with each union in every off-diagonal
rectangle gives an entropy lower bound for the entire family. -/
theorem entropy_lower {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : Finset (Finset I)) (B : J → Finset (Finset I)) (m Q : ℕ)
    (hm : 0 < m) (hq : 0 < Q)
    (hs : ∀ j, B j ⊆ F) (hc : ∀ j, (B j).card = m)
    (hd : ∀ j k, j ≠ k → Disjoint (B j) (B k))
    (hf : ∀ j k, j ≠ k → ∀ z : Finset I,
      (((B j) ×ˢ (B k)).filter fun p => p.1 ∪ p.2 = z).card * Q ≤ m*m) :
    ((Fintype.card J : ℝ) * (Fintype.card J - 1 : ℕ) * m * m) * Real.log Q ≤
      (F.card : ℝ)^2 * unionEntropy F := by
  by_cases hF : 0 < F.card
  · let S := (univ : Finset J).offDiag
    have hn : (F.card : ℝ)^2 ≠ 0 := by positivity
    have hsize : S.card = Fintype.card J * (Fintype.card J - 1) := by
      simp [S, offDiag_card, Nat.mul_sub]
    calc
      _ = ∑ _t ∈ S, (m : ℝ) * m * Real.log Q := by
        rw [sum_const, hsize, nsmul_eq_mul, Nat.cast_mul]
        ring
      _ ≤ ∑ t ∈ S, ∑ z, (unionCount (B t.1 ×ˢ B t.2) z : ℝ) *
          (-Real.log (unionMass F z)) := by
        apply sum_le_sum
        intro t ht
        have hne := (mem_offDiag.mp ht).2.2
        have h := rectangle_lower F hF (B t.1 ×ˢ B t.2)
          (product_subset_product (hs _) (hs _)) Q hq
          (by rw [card_product, hc, hc]; exact hf _ _ hne)
        rw [card_product, hc, hc, Nat.cast_mul] at h
        exact h
      _ ≤ (F.card : ℝ)^2 * unionEntropy F := by
        unfold unionEntropy
        rw [sum_comm, mul_sum]
        apply sum_le_sum
        intro z _
        rw [← sum_mul, ← mul_assoc]
        have he : (F.card : ℝ)^2 * unionMass F z = unionCount (F ×ˢ F) z :=
          mul_div_cancel₀ _ hn
        rw [he]
        exact mul_le_mul_of_nonneg_right (disjoint_count F B hs hd z)
          (surprisal_nonneg F hF z)
  · have h₀ := Nat.eq_zero_of_not_pos hF
    have hJ : IsEmpty J := ⟨fun j => hF (lt_of_lt_of_le (hc j ▸ hm) (card_le_card (hs j)))⟩
    simp [Fintype.card_eq_zero, h₀]

end Capped
