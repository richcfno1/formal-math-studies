import Gas

/-!
# Thinning along a complex ray

Deleting vertices gives the coefficients in the reciprocal coordinate `1/t - 1`.
An incidence count bounds successive coefficients even if the vertex to be
reinserted can depend on the entire deleted set.
-/

open Finset
open scoped Classical
noncomputable section

namespace Shearer

variable {V : Type*} [DecidableEq V] {S : Finset V}

def mass (f : Finset V → ℝ) (S : Finset V) (k : ℕ) : ℝ :=
  ∑ K ∈ powersetCard k S, f (S \ K)

theorem mass_zero (f : Finset V → ℝ) (S : Finset V) : mass f S 0 = f S := by
  simp [mass]

theorem mass_one (f : Finset V → ℝ) (S : Finset V) :
    mass f S 1 = ∑ i ∈ S, f (S.erase i) := by
  simp [mass, powersetCard_one, sdiff_singleton_eq_erase]

theorem mass_nonneg {f : Finset V → ℝ} (hn : ∀ T ⊆ S, 0 ≤ f T) (k : ℕ) :
    0 ≤ mass f S k :=
  sum_nonneg fun _ _ => hn _ sdiff_subset

/-- Each smaller deletion set has exactly `S.card - k` incidences. -/
theorem mass_incidence (f : Finset V → ℝ) (S : Finset V) (k : ℕ) :
    (∑ K ∈ powersetCard (k+1) S, ∑ i ∈ K, f (S \ K.erase i)) =
      ((S.card - k : ℕ) : ℝ) * mass f S k := by
  calc
    _ = ∑ K ∈ powersetCard (k+1) S, ∑ i ∈ S,
        if i ∈ K then f (S \ K.erase i) else 0 := by
      refine sum_congr rfl fun K hK => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hK).1]
    _ = ∑ i ∈ S, ∑ J ∈ powersetCard k S,
        if i ∉ J then f (S \ J) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, ← sum_filter]
      refine sum_bij' (fun K _ => K.erase i) (fun J _ => insert i J) ?_ ?_ ?_ ?_ ?_
      · intro K hK
        obtain ⟨hk, hiK⟩ := mem_filter.mp hK
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hk
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset i K).trans hs,
          by rw [card_erase_of_mem hiK, hc, Nat.add_sub_cancel]⟩, notMem_erase _ _⟩
      · intro J hJ
        obtain ⟨hj, hiJ⟩ := mem_filter.mp hJ
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hj
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi hs,
          by rw [card_insert_of_notMem hiJ, hc]⟩, mem_insert_self _ _⟩
      · exact fun _ hK => insert_erase (mem_filter.mp hK).2
      · exact fun _ hJ => erase_insert (mem_filter.mp hJ).2
      · exact fun _ _ => rfl
    _ = _ := by
      rw [sum_comm, mass, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul,
        card_sdiff_of_subset (mem_powersetCard.mp hJ).1, (mem_powersetCard.mp hJ).2]

theorem mass_step {f : Finset V → ℝ} {c : ℝ} {k : ℕ} (hn : ∀ T ⊆ S, 0 ≤ f T)
    (hstep : ∀ K ∈ powersetCard (k+1) S,
      ∃ i ∈ K, c * f (S \ K) ≤ f (S \ K.erase i)) :
    c * mass f S (k+1) ≤ S.card * mass f S k := by
  have hle : ((S.card - k : ℕ) : ℝ) ≤ S.card := Nat.cast_le.mpr (Nat.sub_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (mass_nonneg hn k))
  rw [← mass_incidence, mass, mul_sum]
  refine sum_le_sum fun K hK => ?_
  obtain ⟨i, hi, h⟩ := hstep K hK
  exact h.trans (single_le_sum (fun j _ => hn (S \ K.erase j) sdiff_subset) hi)

/-- Delete `K` before summing over `I`, or choose `I` first and permit deletions
only outside `I`. This holds for arbitrary complex subset weights. -/
theorem thinning_swap (S : Finset V) (w : Finset V → ℂ) (y : ℂ) :
    (∑ K ∈ S.powerset, y ^ K.card * ∑ I ∈ (S \ K).powerset, w I) =
      ∑ I ∈ S.powerset, (1 + y) ^ (S \ I).card * w I := by
  have hd (K : Finset V) :
      (S \ K).powerset = S.powerset.filter (fun I => Disjoint I K) := by
    ext I
    simp only [mem_filter, mem_powerset, subset_sdiff]
  calc
    _ = ∑ K ∈ S.powerset, ∑ I ∈ S.powerset,
        if Disjoint I K then y ^ K.card * w I else 0 := by
      simp only [hd, sum_filter, mul_sum, mul_ite, mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun I _ => ?_
      have hi : S.powerset.filter (fun K => Disjoint I K) = (S \ I).powerset := by
        ext K
        simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm (a := I)]
      rw [← sum_filter, hi, ← sum_mul]
      have hb := prod_one_add (f := fun _ : V => y) (S \ I)
      simp only [prod_const] at hb
      rw [hb]

theorem thinning_layers (f : Finset V → ℝ) (S : Finset V) (y : ℂ) :
    (∑ k ∈ range (S.card+1), y^k * (mass f S k : ℂ)) =
      ∑ K ∈ S.powerset, y ^ K.card * (f (S \ K) : ℂ) := by
  rw [sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [mass, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  rw [(mem_powersetCard.mp hK).2]

theorem thinning (G : SimpleGraph V) (p : V → ℝ) (S : Finset V) (t : ℂ) (ht : t ≠ 0) :
    Z G (ray p t) S = t ^ S.card *
      ∑ k ∈ range (S.card+1), (1/t - 1)^k * (mass (Z G p) S k : ℂ) := by
  rw [thinning_layers]
  unfold Z
  simp only [Complex.ofReal_sum]
  rw [thinning_swap, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  have hs : t ^ S.card * (1 + (1/t - 1)) ^ (S \ I).card = t ^ I.card := by
    rw [show (1 : ℂ) + (1/t - 1) = t⁻¹ by ring, ← card_sdiff_add_card_eq_card
      (mem_powerset.mp hI), pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]
  rw [← mul_assoc, hs]
  by_cases h : Free G I
  · simp only [ite_eq_left h, ray, ← mul_neg, prod_mul_distrib, prod_const, Complex.ofReal_prod,
      Complex.ofReal_neg]
  · simp [h]

end Shearer
