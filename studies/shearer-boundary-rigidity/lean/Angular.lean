import Deletion

/-!
# A phase-sensitive deletion bound

For an interior set, the quotient of the complex partition functions on
nested sets stays inside a disk centered at one. We use a cross-multiplied
form to carry the same estimate through all the deletions. In the last
insertion we retain the real part of the activity instead of its modulus.
-/

open Finset
noncomputable section
namespace Shearer

theorem angular_chain {a b c : ℝ} {A B C : ℂ} (hb : 0 < b) (hc : 0 ≤ c)
    (hca : c ≤ a) (hAB : ‖A - B‖ * b ≤ (a - b) * ‖B‖)
    (hBC : ‖B - C‖ * b ≤ (b - c) * ‖B‖) :
    ‖A - C‖ * c ≤ (a - c) * ‖C‖ := by
  have hratio : ‖B‖ * c ≤ ‖C‖ * b := by
    linarith only [hBC, mul_le_mul_of_nonneg_right (norm_sub_norm_le B C) hb.le]
  have htri : ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
    simpa only [dist_eq_norm] using dist_triangle A B C
  have hsum : ‖A - C‖ * b ≤ (a - c) * ‖B‖ := by
    linarith only [hAB, hBC, mul_le_mul_of_nonneg_right htri hb.le]
  apply le_of_mul_le_mul_right _ hb
  linarith only [mul_le_mul_of_nonneg_right hsum hc,
    mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hca)]

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : V → ℝ} {z : V → ℂ} {S T : Finset V} {u : V}

/-- Removing any set of vertices changes the complex partition function
by at most the corresponding real relative increment. -/
theorem relative_deletion (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, ‖z i‖ ≤ p i)
    (hS : Interior G p S) (hT : T ⊆ S) :
    ‖Z G z T - Z G z S‖ * Z G p S ≤ (Z G p T - Z G p S) * ‖Z G z S‖ := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases he : T = S
    · simp [he]
    obtain ⟨v, hv, ht⟩ := ssubset_iff_exists_subset_erase.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hT, he⟩)
    let W := S.erase v
    let D := away G W v
    have hw : W ⊂ S := erase_ssubset hv
    have hint : Interior G p W := fun U hU => hS U (hU.trans (erase_subset _ _))
    have hW := hint W Subset.rfl
    have hd : D ⊆ W := away_sub _ _ _
    have hr : Z G p S = Z G p W - p v * Z G p D := by
      simpa only [insert_erase hv] using Z_insert G p (notMem_erase v S)
    have hc : Z G z S = Z G z W - z v * Z G z D := by
      simpa only [insert_erase hv] using Z_insert G z (notMem_erase v S)
    have hsT := Z_anti hp (G := G) (S := S) (fun _ hs => (hS _ hs).le) hT
    refine angular_chain hW (hS S Subset.rfl).le hsT (ih W hw hint ht) ?_
    have hbound : ‖Z G z D‖ * Z G p W ≤ Z G p D * ‖Z G z W‖ := by
      linarith only [ih W hw hint hd, mul_le_mul_of_nonneg_right
        (norm_sub_norm_le (Z G z D) (Z G z W)) hW.le]
    rw [hc, hr, sub_sub_cancel, sub_sub_cancel, norm_mul]
    calc
      _ ≤ p v * ‖Z G z D‖ * Z G p W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hz v) (norm_nonneg _)) hW.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbound (hp v)]

theorem interior_norm (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, ‖z i‖ ≤ p i)
    (hS : Interior G p S) : Z G p S ≤ ‖Z G z S‖ := by
  have h := relative_deletion hp hz hS (empty_subset S)
  rw [Z_empty, Z_empty] at h
  have hnorm := mul_le_mul_of_nonneg_right (norm_sub_norm_le (1 : ℂ) (Z G z S))
    (hS S Subset.rfl).le
  rw [norm_one] at hnorm
  linarith only [h, hnorm]

/-- The inserted set need not be interior. A single coordinate's phase
defect gives an additive correction to the real lower bound. -/
theorem phase_norm (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, ‖z i‖ ≤ p i)
    (hu : u ∉ S) (hS : Interior G p S) :
    Z G p (insert u S) + (p u - (z u).re) * Z G p S ≤ ‖Z G z (insert u S)‖ := by
  let D := away G S u
  have hdiff := relative_deletion hp hz hS (away_sub G S u)
  have hphase : 1 - (z u).re ≤ ‖1 - z u‖ := by
    simpa only [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - z u)
  have htri : (1 - (z u).re) * ‖Z G z S‖ - p u * ‖Z G z D - Z G z S‖ ≤
      ‖Z G z (insert u S)‖ := by
    rw [Z_insert G z hu, show Z G z S - z u * Z G z (away G S u) =
      (1 - z u) * Z G z S - z u * (Z G z D - Z G z S) by unfold D; ring]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_mul, norm_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hphase (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hz u) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (hS S Subset.rfl) (interior_norm hp hz hS))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (interior_norm hp hz hS) (norm_nonneg _))
  rw [Z_insert G p hu]
  unfold D at htri
  linarith only [mul_le_mul_of_nonneg_right htri (hS S Subset.rfl).le,
    mul_le_mul_of_nonneg_left hdiff (hp u)]

theorem phase (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, ‖z i‖ ≤ p i)
    (hu : u ∉ S) (hS : Interior G p S) (hzero : Z G z (insert u S) = 0) :
    Z G p (insert u S) + (p u - (z u).re) * Z G p S ≤ 0 := by
  simpa only [hzero, norm_zero] using phase_norm hp hz hu hS

end Shearer
