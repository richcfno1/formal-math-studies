import CylEquality

/-!
# Improving the maximum test by two degrees

An isolated tie at the first strict potential requires exactly two unit
colors. In the regular profile that means one site color occurs twice.
The middle hinge always detects imbalance in that case. For odd period
the reflected middle hinge is adjacent, ruling out a tie there too.
-/

namespace Cylinder
open Finset

variable {k h r i n : ℕ} (A : Profile k h)

theorem regular_unit (hk : 2 ≤ k) :
    spectrum (regular (by omega : 0 < k) h) 1 = min k h := by
  have hx := unit_count (regular (by omega : 0 < k) h) hk
  rw [low_exact _ (regular_balanced _ _) hk] at hx
  simp only [show 2-1=1 by decide, mul_one, one_mul] at hx
  omega

theorem complement (hi : i < k) (hr : r < k) :
    ∃ j < k, arc A i r + arc A j (k-r) = k+h := by
  have hg := gap_join A i r (k-r)
  rw [Nat.add_sub_of_le hr.le, show gaps A i k = h by simp [gaps,A.period]] at hg
  by_cases hs : i+r < k
  · exact ⟨i+r,hs,by unfold arc; omega⟩
  refine ⟨i+r-k,by omega,?_⟩
  have he := gap_period A (i+r-k) (k-r)
  rw [Nat.sub_add_cancel (by omega)] at he
  unfold arc
  omega

theorem rank_strict (hk : 0 < k) {t : ℕ} (hr : r < k)
    (hgt : k*(t-r)-r*h < rankCost A r t) :
    0 < delta (regular hk h) A t := by
  let B := regular hk h
  have hlt : rankCost B r t < rankCost A r t := by
    rw [low_exact _ (regular_balanced hk h) hr]
    exact hgt
  have hsum := sum_lt_sum (s := range k) (fun s hs =>
    balanced_order B A (regular_balanced hk h) s (mem_range.mp hs) t)
    ⟨r,mem_range.mpr hr,hlt⟩
  have he := (spectral_identity A t).trans (spectral_identity B t).symm
  change 0 < (pot (k+h) (spectrum B) t : ℤ) - pot (k+h) (spectrum A) t
  omega

theorem middle_strict (hk : 0 < k) (hmin : min k h = 2) (hn : ¬ Balanced A) :
    0 < delta (regular hk h) A ((k+h)/2) := by
  unfold Balanced at hn
  push Not at hn
  obtain ⟨r,hr,i,hi,j,hj,hs⟩ := hn
  have hr0 : 0 < r := by
    by_contra! he
    simp [show r = 0 by omega, gaps] at hs
  rcases (show k = 2 ∨ h = 2 by omega) with rfl | rfl
  · have he := gap_sum A 1
    simp only [sum_range_succ, sum_range_zero, zero_add, one_mul] at he
    have hmin : gaps A j 1 < h/2 := by
      rw [show r = 1 by omega] at hs
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
    apply rank_strict A hk (show 1 < 2 by decide)
    rw [one_mul, Nat.sub_eq_zero_of_le (by omega : 2*((2+h)/2-1) ≤ h)]
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j, mem_range.mpr hj, by unfold arc; omega⟩
  have h2 : ∃ s ≤ k/2, ∃ a < k, gaps A a s = 2 := by
    have hi' := gap_limit A i hr.le
    by_cases hsmall : r ≤ k/2
    · exact ⟨r,hsmall,i,hi,by omega⟩
    obtain ⟨a,ha,he⟩ := complement A hj hr
    exact ⟨k-r,by omega,a,ha,by unfold arc at he; omega⟩
  obtain ⟨s,hs,a,ha,h2⟩ := h2
  have him : 2 ≤ gaps A a (k/2) := by
    apply le_trans h2.ge
    exact Nat.sub_le_sub_right (A.mono (Nat.add_le_add_left hs _)) _
  have htotal := signed_total A (k/2) ((k+2)/2)
  have hsum : 0 < ∑ z ∈ range k, (gaps A z (k/2) - ((k+2)/2-k/2)) :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, mem_range.mpr ha, by omega⟩
  apply rank_strict A hk (show k/2 < k by omega)
  simp only [show (k+2)/2-k/2=1 by omega, mul_one] at htotal hsum ⊢
  omega

/-- The sharp test leaves only the even middle degree, and only when
one color occurs twice. -/
theorem maximum_test (hk : 0 < k) (hh : 0 < h) (hn : k+h < 2*n+4)
    (hm : k+h ≠ 2*n ∨ min k h ≠ 2) :
    count (regular hk h) n = count A n ↔ Balanced A := by
  let B := regular hk h
  have hbal := regular_balanced hk h
  have hab := rank_order B A (balanced_order B A hbal)
  refine ⟨fun he => ?_, fun ha => same_counts B A ((balanced_iff B A hbal).mpr ha) n⟩
  by_contra hne
  have hdiff := (balanced_iff B A hbal).not.mpr hne
  obtain ⟨hk',hh',_⟩ := separated B A hk hh hab hdiff
  obtain ⟨hz,hz',hmid⟩ := (tie_test B A hk hh hab n).mp he
  have hpos : 0 < delta B A n := by
    obtain ⟨t,ht,ht'⟩ := short_hinge B A hab hdiff
    have hgt : 0 < delta B A t := by unfold delta; omega
    have : t = n := by
      by_contra hneq
      rcases (by omega : t < n ∨ t = n+1) with e | rfl
      · exact hgt.ne' (hz t e)
      exact hgt.ne' hz'
    rwa [← this]
  have heq := hmid.resolve_left hpos.ne'
  have hmin : min k h = 2 := (regular_unit hk').symm.trans heq
  have hs : k+h ≠ 2*n := hm.resolve_right (not_not.mpr hmin)
  have hp : 0 < delta B A ((k+h)/2) := middle_strict A hk hmin hne
  rcases (by omega : (k+h)/2 < n ∨ (k+h)/2 = n+1 ∨ k+h = 2*n+1) with e | e | e
  · exact hp.ne' (hz _ e)
  · rw [e] at hp; exact hp.ne' hz'
  · have he' := delta_symm B A (show n ≤ k+h by omega)
    rw [show k+h-n = n+1 by omega, hz'] at he'
    exact hpos.ne he'

end Cylinder
