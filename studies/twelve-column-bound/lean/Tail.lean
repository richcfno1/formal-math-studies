import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace TwelveColumnBound
open Finset

/-- A collection of light columns with two heavier columns in reserve.
Taking any subset of the light columns gives all three bounds on its score. -/
theorem light_subset {I : Type} [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {V U : Finset I} (hV : ∑ i ∈ V, w i ≤ 1) (hU : U ⊆ V)
    {a b : I} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hna : a ∉ U) (hnb : b ∉ U)
    {z₀ z₁ : ℝ} (h₀ : z₀ ≤ w b) (h₁ : w b ≤ z₁)
    (h₂ : w b ≤ w a) (hmid : ∀ i ∈ U, w i ≤ w b) :
    ∑ i ∈ U, w i ≤ min (U.card * z₁) (min (1 - 2 * z₀) (U.card / ((U.card : ℝ) + 2))) := by
  have sub : insert a (insert b U) ⊆ V :=
    insert_subset ha (insert_subset hb hU)
  have total := (sum_le_sum_of_subset_of_nonneg sub
    (f := w) (fun i _ _ => hw i)).trans hV
  rw [sum_insert (by simp [hab, hna]), sum_insert hnb] at total
  have cap := sum_le_sum (s := U) (f := w) (g := fun _ => w b) hmid
  rw [sum_const, nsmul_eq_mul] at cap
  have card : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  refine le_min (cap.trans (mul_le_mul_of_nonneg_left h₁ card)) (le_min (by linarith) ?_)
  apply (le_div_iff₀ (by linarith : 0 < (U.card : ℝ) + 2)).2
  nlinarith [mul_le_mul_of_nonneg_left total card, mul_le_mul_of_nonneg_left h₂ card]

/-- For five edges in a direction, the four ordinary lower endpoints have
a pair of branches covering the mark, and two lower points in their intersection. -/
theorem five_charge {I : Type} [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : Finset I → ℝ) (L N B C : Finset I) (hl : L ⊆ N) (hb : N ⊆ B) (hc : N ⊆ C)
    {u e P Q : ℝ} (mark : 1 - u ≤ ∑ i ∈ B ∪ C, w i)
    (flat : ∀ A, A = L ∨ A = N ∨ A = B ∨ A = C → e ≤ E A)
    (lowL : P ≤ 2 * E L + 7 / 10 * ∑ i ∈ L, w i)
    (lowN : P ≤ 2 * E N + 7 / 10 * ∑ i ∈ N, w i)
    (highB : Q ≤ E B - 7 / 10 * ∑ i ∈ B, w i)
    (highC : Q ≤ E C - 7 / 10 * ∑ i ∈ C, w i) :
    max (4 * e) (P + 2 * Q + 7 / 10 * (1 - u)) ≤ E L + E N + E B + E C := by
  apply max_le
  · linarith [flat L (by simp), flat N (by simp), flat B (by simp), flat C (by simp)]
  have mono : ∀ A D : Finset I, A ⊆ D → ∑ i ∈ A, w i ≤ ∑ i ∈ D, w i :=
    fun _ _ h => sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)
  have h : (∑ i ∈ B ∪ C, w i) + (∑ i ∈ B ∩ C, w i) =
      (∑ i ∈ B, w i) + (∑ i ∈ C, w i) := sum_union_inter
  linarith [mono L N hl, mono N (B ∩ C) (subset_inter hb hc)]

/-- Integer envelopes for links with at least eight triangles. Values for fewer
than twelve edges are grouped. At twenty or more edges only the trivial bound
by all triples on eight points is used. -/
def linkCap (e : ℕ) : ℕ :=
  if e ≤ 11 then 6 else if e ≤ 12 then 8 else if e ≤ 14 then 11 else
  if e ≤ 15 then 12 else if e ≤ 16 then 14 else if e ≤ 17 then 17 else
  if e ≤ 18 then 21 else if e ≤ 19 then 22 else 56

theorem link_arithmetic {t e : ℕ} (ht : 8 ≤ t) (hl : t ≤ linkCap e)
    (he : e + t ≤ 43) : t + 15 ≤ 2 * e := by
  unfold linkCap at hl
  split_ifs at hl <;> omega

/-- Double-count links of a family of triples on nine points. Here t counts
the selected four-sets containing each point. -/
theorem triples_needed (e t : Fin 9 → ℕ) (d₃ : ℕ)
    (h₁ : (∑ i, e i) = 3 * d₃) (h₂ : 128 ≤ ∑ i, t i)
    (h₃ : ∀ i, 8 ≤ t i) (h₄ : ∀ i, t i ≤ linkCap (e i))
    (h₅ : ∀ i, e i + t i ≤ d₃) : 44 ≤ d₃ := by
  by_contra! h
  have g := sum_le_sum (s := univ) (f := fun i => t i + 15) (g := fun i => 2 * e i)
    fun i _ => link_arithmetic (h₃ i) (h₄ i) ((h₅ i).trans (by omega))
  rw [sum_add_distrib, ← mul_sum, h₁, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at g
  omega

end TwelveColumnBound
