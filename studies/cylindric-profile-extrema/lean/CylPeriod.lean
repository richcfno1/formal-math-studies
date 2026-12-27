import CylRange

/-!
# A lower bound on the first missing residue

If every mark has another mark exactly d sites ahead, translation
by d advances a fixed number of ranks. It must preserve the sequence
of starts of unmarked runs. Counting those starts in one short period
gives N ≤ d times their total number.
-/

namespace Cylinder
open Finset
variable {k h d r : ℕ} (A : Profile k h)

theorem all_hits (hd : d < k+h) (hz : spectrum A d = 0) :
    ∀ i < k, ∃ r < k, arc A i r = d := by
  let f (i : ℕ) := ∑ r ∈ range k, if d = arc A i r then 1 else 0
  have he (i : ℕ) (_ : i ∈ range k) : f i ≤ 1 := hit_unique A d i
  have hs : ∑ i ∈ range k, f i = ∑ _i ∈ range k, 1 := by
    simpa [hz,hits,f] using spectrum_hits A hd
  intro i hi
  have h1 := (sum_eq_sum_iff_of_le he).mp hs i (mem_range.mpr hi)
  by_contra! hn
  have hzero : f i = 0 := sum_eq_zero (fun j hj =>
    ite_eq_right (Ne.symm (hn j (mem_range.mp hj))))
  omega

theorem constant_rank (hk : 0 < k) (hd : d < k+h) (hz : spectrum A d = 0) :
    ∃ r < k, ∀ i, arc A i r = d := by
  have he (i : ℕ) : ∃ r < k, arc A i r = d := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < k
      · exact all_hits A hd hz i hi
      obtain ⟨r,hr,he⟩ := ih (i-k) (by omega)
      refine ⟨r,hr,?_⟩
      rw [← Nat.sub_add_cancel (show k ≤ i by omega), arc, gap_period]
      exact he
  choose f hf heq using he
  have hmon : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    by_contra! hn
    have ha := A.mono (show i+1+f (i+1) ≤ i+f i by omega)
    have hb := A.mono (show i ≤ i+1 by omega)
    have hc := gap_add A i (f i)
    have hd := gap_add A (i+1) (f (i+1))
    have hx := heq i
    have hy := heq (i+1)
    unfold arc at hx hy
    omega
  have hper (i : ℕ) : f (i+k) = f i := by
    apply (arc_strict A i).injective
    have := heq (i+k)
    rw [arc, gap_period] at this
    exact this.trans (heq i).symm
  refine ⟨f 0, hf 0, fun i => ?_⟩
  have ht : f i = f 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i ≤ k
      · have hp := hper 0
        rw [zero_add] at hp
        exact le_antisymm ((hmon hi).trans_eq hp) (hmon (Nat.zero_le i))
      rw [← Nat.sub_add_cancel (show k ≤ i by omega), hper, ih _ (by omega)]
  rw [← ht, heq]

theorem period_sum (f : ℕ → ℕ) (hk : ∀ i, f (i+k) = f i) (hr : ∀ i, f (i+r) = f i) :
    r * ∑ i ∈ range k, f i = k * ∑ i ∈ range r, f i := by
  have e1 : ∑ j ∈ range r, ∑ i ∈ range k, f (i+j) = r * ∑ i ∈ range k, f i := by
    simp [sum_rotate f hk]
  have e2 : ∑ i ∈ range k, ∑ j ∈ range r, f (i+j) = k * ∑ i ∈ range r, f i := by
    have h (i : ℕ) : ∑ j ∈ range r, f (i+j) = ∑ i ∈ range r, f i := by
      simpa only [add_comm _ i] using sum_rotate f hr i
    simp [h]
  rw [← e1, ← e2, sum_comm]

theorem period_bound (hk : 2 ≤ k) (hd : 0 < d) (hd' : d < k+h)
    (hu : 0 < spectrum A 1) (hz : spectrum A d = 0) : k+h ≤ d * spectrum A 1 := by
  obtain ⟨r,hr,he⟩ := constant_rank A (by omega) hd' hz
  have hpos : 0 < r := by
    by_contra! hn
    have := he 0
    simp [show r = 0 by omega, arc, gaps] at this
    omega
  have heq : k*d = r*(k+h) := by
    have hs : ∑ i ∈ range k, arc A i r = k*d := by simp [he]
    rw [← hs, mul_add, mul_comm r k]
    simp [arc, sum_add_distrib, gap_sum]
  let f (i : ℕ) := 1 - (2 - arc A i 1)
  have hf : ∑ i ∈ range k, f i = spectrum A 1 := by
    have hs : ∑ i ∈ range k, (f i + (2 - arc A i 1)) = k := by
      have h (i : ℕ) : f i + (2 - arc A i 1) = 1 := by unfold f arc; omega
      simp [h]
    rw [sum_add_distrib] at hs
    exact Nat.add_right_cancel (hs.trans (unit_count A hk).symm)
  have hp (i : ℕ) : f (i+r) = f i := by
    have hh1 := he i
    have hh2 := he (i+1)
    have hg := (gap_join A i r 1).symm
    rw [add_comm r, gap_join] at hg
    unfold arc at hh1 hh2
    unfold f arc
    omega
  have hl := period_sum f (k := k) (fun i => by simp [f,arc,gap_period]) hp
  rw [hf] at hl
  have hy : k ≤ r * spectrum A 1 := by
    have ha := Nat.mul_pos hpos hu
    rw [hl] at ha ⊢
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left ha)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  rw [← mul_assoc, heq, mul_comm r, mul_assoc, mul_comm k (k+h)]
  exact Nat.mul_le_mul_left _ hy

end Cylinder
