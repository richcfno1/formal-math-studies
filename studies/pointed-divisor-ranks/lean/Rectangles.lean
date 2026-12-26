import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
The finite optimization is symmetric in the number of vertices and the
multiplicity. The extra zero gives a value even when no rectangle fits.
-/

namespace Bundle
open Finset

/-- Integer side lengths inside the ambient box with enough area. -/
def Fits (n m r p t : ℤ) : Prop :=
  1 ≤ p ∧ p ≤ n ∧ 1 ≤ t ∧ t ≤ m ∧ r + 1 ≤ p * t

/-- All attainable opposite-corner areas, augmented by zero. -/
def areas (n m r : ℤ) : Finset ℤ :=
  insert 0 ((((Icc 1 n) ×ˢ (Icc 1 m)).filter fun x => r + 1 ≤ x.1 * x.2).image
    fun x => (n - x.1) * (m - x.2))

def gain (n m r : ℤ) : ℤ :=
  (areas n m r).max' ⟨0, mem_insert_self ..⟩

def bound (n m r : ℤ) : ℤ :=
  (n - 1) * (m - 1) + r - gain n m r

theorem gain_nonneg (n m r : ℤ) : 0 ≤ gain n m r :=
  le_max' (areas n m r) 0 (mem_insert_self ..)

theorem le_gain {n m r p t : ℤ} (h : Fits n m r p t) :
    (n - p) * (m - t) ≤ gain n m r := by
  apply le_max'
  refine mem_insert_of_mem (mem_image.mpr ⟨(p, t), ?_, rfl⟩)
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨h.1, h.2.1⟩, mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩, h.2.2.2.2⟩

theorem gain_spec {n m r : ℤ} (h : 0 < gain n m r) :
    ∃ p t, Fits n m r p t ∧ (n - p) * (m - t) = gain n m r := by
  have ha : gain n m r ∈ areas n m r := max'_mem _ _
  obtain ⟨⟨p, t⟩, hpt, he⟩ := mem_image.mp ((mem_insert.mp ha).resolve_left h.ne')
  obtain ⟨hprod, har⟩ := mem_filter.mp hpt
  obtain ⟨hp, ht⟩ := mem_product.mp hprod
  exact ⟨p, t, ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2, (mem_Icc.mp ht).1,
    (mem_Icc.mp ht).2, har⟩, he⟩

theorem gain_swap_le (n m r : ℤ) : gain n m r ≤ gain m n r := by
  by_cases hg : 0 < gain n m r
  · obtain ⟨p, t, ⟨hp, hpn, ht, htm, hs⟩, he⟩ := gain_spec hg
    rw [← he, mul_comm]
    exact le_gain ⟨ht, htm, hp, hpn, by rwa [mul_comm]⟩
  · exact (le_of_not_gt hg).trans (gain_nonneg ..)

theorem gain_symm (n m r : ℤ) : gain n m r = gain m n r :=
  le_antisymm (gain_swap_le ..) (gain_swap_le ..)

theorem bound_symm (n m r : ℤ) : bound n m r = bound m n r := by
  unfold bound
  rw [gain_symm n m r, mul_comm]

theorem gain_pos_iff {n m r : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 0 ≤ r) :
    0 < gain n m r ↔ r < (n - 1) * (m - 1) := by
  constructor
  · intro hg
    obtain ⟨p, t, ⟨hp, hpn, ht, htm, hs⟩, he⟩ := gain_spec hg
    have hp' : p < n := hpn.lt_of_ne fun h => by
      rw [h, sub_self, zero_mul] at he
      exact hg.ne he
    have ht' : t < m := htm.lt_of_ne fun h => by
      rw [h, sub_self, mul_zero] at he
      exact hg.ne he
    have hle : p * t ≤ (n - 1) * (m - 1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  · intro h
    have hn' : 1 < n := hn.lt_of_ne fun hn1 => by
      rw [← hn1, sub_self, zero_mul] at h
      exact h.not_ge hr
    have hm' : 1 < m := hm.lt_of_ne fun hm1 => by
      rw [← hm1, sub_self, mul_zero] at h
      exact h.not_ge hr
    have hf : Fits n m r (n - 1) (m - 1) := ⟨by omega, by omega, by omega, by omega, by omega⟩
    exact lt_of_lt_of_le (mul_pos (by omega) (by omega)) (le_gain hf)

/-- No full row or column is redundant at a positive maximum. -/
theorem small_defect {n m r p t : ℤ} (hr : 0 ≤ r) (hg : 0 < gain n m r)
    (hf : Fits n m r p t) (he : (n - p) * (m - t) = gain n m r) :
    p * t - (r + 1) < p ∧ p * t - (r + 1) < t := by
  obtain ⟨hp, hpn, ht, htm, _⟩ := hf
  constructor
  · by_contra! h
    have harea : r + 1 ≤ p * (t - 1) := by rw [mul_sub, mul_one]; omega
    have ht' : 1 < t := ht.lt_of_ne fun h1 => by
      rw [← h1, sub_self, mul_zero] at harea
      omega
    have hsmall := le_gain (show Fits n m r p (t - 1) from
      ⟨hp, hpn, by omega, by omega, harea⟩)
    have hp' : p < n := hpn.lt_of_ne fun h1 => by
      rw [h1, sub_self, zero_mul] at he
      exact hg.ne he
    linarith
  · by_contra! h
    have harea : r + 1 ≤ (p - 1) * t := by rw [sub_mul, one_mul]; omega
    have hp' : 1 < p := hp.lt_of_ne fun h1 => by
      rw [← h1, sub_self, zero_mul] at harea
      omega
    have hsmall := le_gain (show Fits n m r (p - 1) t from
      ⟨by omega, by omega, ht, htm, harea⟩)
    have ht' : t < m := htm.lt_of_ne fun h1 => by
      rw [h1, sub_self, mul_zero] at he
      exact hg.ne he
    linarith

/-- First multiplicity where the degree of the constant divisor is sharp. -/
def transition (n r : ℤ) : ℤ :=
  n * ((r + 1) / 2) + (r + 1) % 2

/-- Comparing widths one and two suffices to detect the transition.
For every width at least three we only need the height bound t ≥ 1. -/
theorem transition_iff {n m r : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    bound n m r = n * r ↔ transition n r ≤ m := by
  let a := (r + 1) / 2
  let b := (r + 1) % 2
  have ha : 1 ≤ a := by omega
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨by omega, by omega⟩
  have hR : r + 1 = 2 * a + b := by omega
  have hnR : n * (r + 1) = 2 * (n * a) + n * b := by rw [hR, mul_add, mul_left_comm n 2 a]
  have hbase : 0 < n - 1 := by omega
  unfold bound
  change _ ↔ n * a + b ≤ m
  constructor
  · intro h
    have hwide : r + 1 ≤ m := by
      by_contra! hshort
      linarith only [h, gain_nonneg n m r, mul_pos hbase (sub_pos.mpr hshort)]
    have htwo : Fits n m r 2 (a + b) :=
      ⟨by omega, hn, by omega, by omega, by omega⟩
    linarith only [h, le_gain htwo, hR, hnR]
  · intro h
    have hwide : r + 1 ≤ m := by
      linarith only [h, hR, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ a by omega)]
    have hone : Fits n m r 1 (r + 1) := ⟨by omega, by omega, by omega, hwide, by omega⟩
    apply le_antisymm
    · linarith only [le_gain hone]
    by_cases hg : 0 < gain n m r
    · obtain ⟨p, t, ⟨hp, hpn, ht, _, hs⟩, he⟩ := gain_spec hg
      rcases eq_or_lt_of_le hp with h1 | h1
      · subst p
        have hrt : r + 1 ≤ t := by simpa using hs
        linarith only [he, mul_nonneg hbase.le (sub_nonneg.mpr hrt)]
      rcases eq_or_lt_of_le (show 2 ≤ p by omega) with h2 | h2
      · subst p
        have ht2 : a + b ≤ t := by omega
        linarith only [he, h, hR, hnR,
          mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ht2)]
      have hw : 0 ≤ (p - 3) * (m - 1) := mul_nonneg (by omega) (by omega)
      have hh : 0 ≤ (n - p) * (t - 1) :=
        mul_nonneg (sub_nonneg.mpr hpn) (sub_nonneg.mpr ht)
      have hb' : 0 ≤ (n - 1) * (1 - b) := mul_nonneg hbase.le (sub_nonneg.mpr hb.2)
      linarith only [he, h, hR, hnR, hw, hh, hb', ha, hb.1]
    · linarith only [hg, mul_nonneg hbase.le (sub_nonneg.mpr hwide)]

end Bundle
