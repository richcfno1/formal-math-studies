import CylSpectrum

/-!
# Rank-by-rank hinge bounds and equality tests

At fixed rank the gap values lie between zero and h with known sum.
A hinge has minimum total on adjacent integers, maximum total on the
two endpoints. Equality for every hinge recovers the respective supports.
-/

namespace Cylinder
open Finset
variable {k h r t : ℕ} (A : Profile k h)

/-- The signed displacement is fixed after summing over starting marks. -/
theorem signed_total (r t : ℕ) :
    rankCost A r t + r*h = k*(t-r) + ∑ i ∈ range k, (gaps A i r - (t-r)) := by
  have he (i : ℕ) : t - arc A i r + gaps A i r = t-r + (gaps A i r - (t-r)) := by
    unfold arc
    omega
  rw [rankCost, ← gap_sum A r, ← sum_add_distrib]
  simp only [he, sum_add_distrib, sum_const, card_range, smul_eq_mul]

theorem hinge_low (r t : ℕ) : k*(t-r) - r*h ≤ rankCost A r t := by
  have := signed_total A r t
  omega

theorem low_exact (hbal : Balanced A) (hr : r < k) (t : ℕ) :
    rankCost A r t = k*(t-r) - r*h := by
  have hs := signed_total A r t
  by_cases ht : ∃ i ∈ range k, gaps A i r < t-r
  · obtain ⟨i, hi, hi'⟩ := ht
    have he (j : ℕ) (hj : j ∈ range k) : gaps A j r - (t-r) = 0 := by
      have := hbal r hr j (mem_range.mp hj) i (mem_range.mp hi)
      omega
    rw [sum_eq_zero he] at hs
    omega
  · push Not at ht
    have he (j : ℕ) (hj : j ∈ range k) : t - arc A j r = 0 := by
      have := ht j hj
      unfold arc
      omega
    unfold rankCost at *
    rw [sum_eq_zero he] at hs ⊢
    omega

theorem low_rigid
    (he : ∀ r < k, ∀ t, rankCost A r t = k*(t-r) - r*h) : Balanced A := by
  intro r hr i hi j hj
  by_contra! h
  let t := r + gaps A j r + 1
  have hpos : 0 < rankCost A r t :=
    sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j, mem_range.mpr hj, by unfold arc t; omega⟩
  have hneg : 0 < ∑ z ∈ range k, (gaps A z r - (t-r)) :=
    sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i, mem_range.mpr hi, by unfold t; omega⟩
  have := signed_total A r t
  have hmin := he r hr t
  omega

theorem chord {x u : ℕ} (hx : x ≤ h) :
    h * (u-x) + min u h * x ≤ h * u := by
  rcases le_total x u with hxu | hux
  · rw [Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left h hxu
    have := Nat.mul_le_mul_right x (min_le_right u h)
    omega
  · rw [Nat.sub_eq_zero_of_le hux, mul_zero, zero_add, mul_comm h u]
    exact Nat.mul_le_mul (min_le_left _ _) hx

theorem chord_exact {x u : ℕ} (hx : x = 0 ∨ x = h) :
    h * (u-x) + min u h * x = h * u := by
  rcases hx with rfl | rfl
  · simp
  rw [mul_comm (min _ _), ← mul_add]
  congr 1
  omega

theorem hinge_high (hr : r < k) (t : ℕ) :
    h * rankCost A r t + min (t-r) h * (r*h) ≤ k * (h * (t-r)) := by
  rw [rankCost, ← gap_sum A r, mul_sum, mul_sum, ← sum_add_distrib]
  have hh (i : ℕ) (_ : i ∈ range k) :
      h * (t - arc A i r) + min (t-r) h * gaps A i r ≤ h * (t-r) := by
    rw [arc, ← Nat.sub_sub]
    exact chord (gap_limit A i hr.le)
  simpa only [sum_const, card_range, smul_eq_mul] using sum_le_sum hh

theorem high_exact (hp : Packed A) (hr : r < k) (t : ℕ) :
    h * rankCost A r t + min (t-r) h * (r*h) = k * (h * (t-r)) := by
  rw [rankCost, ← gap_sum A r, mul_sum, mul_sum, ← sum_add_distrib]
  have hh (i : ℕ) (hi : i ∈ range k) :
      h * (t - arc A i r) + min (t-r) h * gaps A i r = h * (t-r) := by
    rw [arc, ← Nat.sub_sub]
    exact chord_exact (hp r hr i (mem_range.mp hi))
  simpa only [sum_const, card_range, smul_eq_mul] using sum_congr rfl hh

theorem high_rigid (hh : 0 < h)
    (he : ∀ r < k, h * rankCost A r (r+1) + r*h = k*h) : Packed A := by
  intro r hr i hi
  by_contra! hmid
  have hx := gap_limit A i hr.le
  have hsum : h * rankCost A r (r+1) + r*h < k*h := by
    rw [rankCost, ← gap_sum A r, mul_sum, ← sum_add_distrib]
    have hle (j : ℕ) (_ : j ∈ range k) :
        h * (r+1 - arc A j r) + gaps A j r ≤ h := by
      have := chord (u := 1) (gap_limit A j hr.le)
      rw [min_eq_left hh, one_mul, mul_one] at this
      rwa [arc, ← Nat.sub_sub, Nat.add_sub_cancel_left]
    have hlt : h * (r+1 - arc A i r) + gaps A i r < h := by
      rw [show r+1 - arc A i r = 0 by unfold arc; omega, mul_zero]
      omega
    simpa only [sum_const, card_range, smul_eq_mul] using
      sum_lt_sum hle ⟨i, mem_range.mpr hi, hlt⟩
  exact hsum.ne (he r hr)

end Cylinder
