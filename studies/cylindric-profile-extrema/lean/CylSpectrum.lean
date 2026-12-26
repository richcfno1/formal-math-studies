import CylGeometry

/-!
# From ordered marks to Borodin exponents

Each mark has precisely one site at every forward distance strictly less
than the circumference. Subtracting targets which are themselves marked
leaves the ordered pairs with the other color. The residue N is separate.
-/

namespace Cylinder
open Finset

variable {k h : ℕ} (A : Profile k h)

def hits (d : ℕ) : ℕ :=
  ∑ i ∈ range k, ∑ r ∈ range k, if d = arc A i r then 1 else 0

def spectrum (d : ℕ) : ℕ :=
  if d = k+h then 1 else k - hits A d

def rankCost (r t : ℕ) := ∑ i ∈ range k, (t - arc A i r)

theorem hit_unique (d i : ℕ) :
    (∑ r ∈ range k, if d = arc A i r then 1 else 0) ≤ 1 := by
    by_cases h : ∃ r ∈ range k, d = arc A i r
    · obtain ⟨r,hr,rfl⟩ := h
      rw [sum_eq_single_of_mem r hr]
      · simp
      · exact fun s _ hs => ite_eq_right (fun he => hs ((arc_strict A i).injective he.symm))
    · push Not at h
      rw [sum_eq_zero (fun r hr => ite_eq_right (h r hr))]
      decide

theorem hits_bound (d : ℕ) : hits A d ≤ k := by
  simpa [hits] using sum_le_sum (s := range k) (fun i _ => hit_unique A d i)

theorem spectrum_hits {d : ℕ} (hd : d < k+h) :
    spectrum A d + hits A d = k := by
  rw [spectrum, ite_eq_right hd.ne]
  exact Nat.sub_add_cancel (hits_bound A _)

theorem spectrum_zero (hk : 0 < k) : spectrum A 0 = 0 := by
  have hh : hits A 0 = k := by
    have he (i : ℕ) :
        (∑ r ∈ range k, if 0 = arc A i r then 1 else 0) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
      · simp [arc,gaps]
      · intro r _ hr
        exact ite_eq_right (by unfold arc; omega)
    simp [hits, he]
  rw [spectrum, ite_eq_right (by omega), hh, Nat.sub_self]

theorem counted_ranks (t : ℕ) :
    (∑ d ∈ range (k+h), (t-d) * hits A d) = ∑ r ∈ range k, rankCost A r t := by
  simp only [hits, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  unfold rankCost
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (arc_bound A i (mem_range.mp hr)))]

theorem spectral_identity (t : ℕ) :
    pot (k+h) (spectrum A) t + ∑ r ∈ range k, rankCost A r t =
      (∑ d ∈ range (k+h), (t-d) * k) + (t-(k+h)) := by
  rw [pot, sum_range_succ, ← counted_ranks, Nat.add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    rw [← mul_add, spectrum_hits A (mem_range.mp hd)]
  · simp [spectrum]

theorem rank_affine {t r : ℕ} (hr : r < k) (ht : k+h ≤ t) :
    rankCost A r t + (k*r + r*h) = k*t := by
  have ha : ∑ i ∈ range k, arc A i r = k*r + r*h := by
    simp [arc, sum_add_distrib, gap_sum]
  rw [rankCost, ← ha, ← sum_add_distrib]
  have h (i : ℕ) : t - arc A i r + arc A i r = t :=
    Nat.sub_add_cancel ((arc_bound A i hr).le.trans ht)
  simp [h]

theorem tail_equal (B : Profile k h) (t : ℕ) (ht : k+h ≤ t) :
    pot (k+h) (spectrum A) t = pot (k+h) (spectrum B) t := by
  have h : ∑ r ∈ range k, rankCost A r t = ∑ r ∈ range k, rankCost B r t :=
    sum_congr rfl fun r hr => Nat.add_right_cancel
      ((rank_affine A (mem_range.mp hr) ht).trans (rank_affine B (mem_range.mp hr) ht).symm)
  have := spectral_identity A t
  rw [h] at this
  exact Nat.add_right_cancel (this.trans (spectral_identity B t).symm)

end Cylinder
