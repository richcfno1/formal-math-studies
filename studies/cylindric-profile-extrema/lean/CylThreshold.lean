import CylSupply

/-!
# A sharp half-period threshold for every comparable pair
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section
variable {k h n a b t : ℕ} (A B : Profile k h)

theorem step_strict (hk : 2 ≤ k) (L : ℕ) (r : ℕ → ℕ) (hr : 2 ≤ r 1)
    (ha : 0 < a) (hab : a < b) (hb : b < k+h) (hm : spectrum A = pair r a (b+1))
    (hshort : 2*(a+1) ≤ k+h) (hn : a+2 ≤ n) :
    0 < coeff n (step (k+h) L r a b) := by
  by_cases hs : a ≤ 2
  · have hsize : a + a*(a-1) ≤ n := by
      rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;> omega
    exact grant_strict (euler_shift L r hr ha hab hb) ha hsize
  by_cases hr' : 3 ≤ r 1
  · exact spare_one L r hr' ha hab hb (by omega)
  have hu : spectrum A 1 = 2 := by
    rw [hm]
    simp [pair, add, show 1 ≠ a by omega, show b ≠ 0 by omega]
    omega
  have hp (d : ℕ) (hd : 0 < d) (hsmall : d ≤ 3) (hd' : d < a) : 0 < r d := by
    have hpos : 0 < spectrum A d := by
      by_contra! he
      have he' := period_bound A hk hd (by omega) (by omega) (by omega)
      rw [hu] at he'
      omega
    rw [hm] at hpos
    simpa [pair, add, hd'.ne, show d ≠ b+1 by omega] using hpos
  have hg := spare_pair L r hr (by omega) hab hb (hp 2 (by omega) (by omega) (by omega))
    (or_iff_not_imp_left.mpr fun hn => hp 3 (by omega) (by omega) (by omega))
  exact grant_strict hg (by decide) (by omega)

theorem strict_hinge (hk : 0 < k) (hh : 0 < h)
    (hab : Above (k+h) (spectrum A) (spectrum B))
    (ht : pot (k+h) (spectrum B) t < pot (k+h) (spectrum A) t)
    (hn : t < n) : count B n < count A n := by
  have hne : ¬ ∀ d ≤ k+h, spectrum A d = spectrum B d := by
    intro he
    apply ht.ne'
    refine sum_congr rfl fun d hd => ?_
    rw [he d (Nat.le_of_lt_succ (mem_range.mp hd))]
  obtain ⟨hk',_,_⟩ := separated A B hk hh hab hne
  rw [count, count, ← sub_pos, ← map_sub]
  rcases transfer A B hk hh hab hne n with h1 | h2
  · have he0 := curvature (spectrum A) (Nat.zero_le (k+h))
    simp only [pot_zero, Nat.reduceSub, zero_add, mul_zero,
      spectrum_zero A hk] at he0
    have : 2 ≤ t := by
      by_contra! hlt
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp [pot_zero] at ht
      omega
    exact grant_strict h1 (by decide) (by omega)
  obtain ⟨w,hw,hw0,_,a,b,r,ha,hab',hb,hr,hm,he,hmin⟩ :=
    reduce hab (spectrum_zero A hk) ⟨t,ht⟩ h2
  obtain ⟨s,hs,hps⟩ := short_hinge A B hab hne
  have hshort := hmin s hps
  have hnn := hmin t ht
  have hdiff : 0 < coeff n (euler (k+h) n (spectrum A) - euler (k+h) n w) := by
    rw [he,hm]
    exact step_strict A hk' n r hr ha hab' hb hm (by omega) (by omega)
  have hc := compare_two hw hw0 h2 n n
  rw [map_sub] at hdiff hc ⊢
  omega

theorem half_test (hk : 0 < k) (hh : 0 < h)
    (hab : Above (k+h) (spectrum A) (spectrum B)) (hn : k+h < 2*n) :
    count A n = count B n ↔ ∀ d ≤ k+h, spectrum A d = spectrum B d := by
  refine ⟨fun he => ?_, fun he => same_counts A B he n⟩
  by_contra hne
  obtain ⟨t,ht,hl⟩ := short_hinge A B hab hne
  exact (strict_hinge A B hk hh hab hl (show t < n by omega)).ne he.symm

theorem extremes_rigid (hk : 0 < k) (hh : 0 < h) (hn : k+h < 2*n) :
    (count A n = count (clump hk h) n ↔ Packed A) ∧
    (count (regular hk h) n = count A n ↔ Balanced A) := by
  have hp := clump_packed hk h
  have hb := regular_balanced hk h
  exact ⟨(half_test A _ hk hh (rank_order _ _ (packed_order A _ hh hp)) hn).trans
      (packed_iff A _ hh hp),
    (half_test _ A hk hh (rank_order _ _ (balanced_order _ A hb)) hn).trans
      (balanced_iff _ A hb)⟩

end
end Cylinder
