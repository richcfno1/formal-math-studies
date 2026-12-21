import RootDefs

/-! # Finite decomposition into indicators of upper sets -/

namespace Trigger
open Finset
variable {α : Type}

/-- Removing the smallest positive level preserves monotonicity and strictly
shrinks the positive support. Each removed layer has nonnegative total score. -/
theorem layer_bound (V : Finset α) (E : Finset (Finset α)) (g b : Finset α → ℝ)
    (hn : ∀ s ∈ V.powerset, 0 ≤ g s)
    (hs : ∀ s ∈ V.powerset, s ∉ E → g s = 0)
    (hg : ∀ s ∈ V.powerset, ∀ t ∈ V.powerset, s ⊆ t → g s ≤ g t)
    (ht : ∀ A ⊆ E, upperOn V A → 0 ≤ ∑ s ∈ A, b s) :
    0 ≤ ∑ s ∈ V.powerset, g s * b s := by
  induction hcard : (V.powerset.filter fun s => 0 < g s).card using
      Nat.strong_induction_on generalizing g with
  | ind n ih =>
    let A := V.powerset.filter fun s => 0 < g s
    by_cases hA : A.Nonempty
    · have hsub : A ⊆ E := by
        intro s h
        obtain ⟨hV, hpos⟩ := mem_filter.mp h
        exact by_contra fun hE => hpos.ne' (hs s hV hE)
      have hup : upperOn V A := by
        intro s h t hV hst
        obtain ⟨hsV, hpos⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hV, hpos.trans_le (hg s hsV t hV hst)⟩
      obtain ⟨x, hx, hmin⟩ := A.exists_min_image g hA
      have hxpos : 0 < g x := (mem_filter.mp hx).2
      let f := fun s => max (g s - g x) 0
      have fnn : ∀ s ∈ V.powerset, 0 ≤ f s := fun _ _ => le_max_right _ _
      have fzero : ∀ s ∈ V.powerset, s ∉ E → f s = 0 := by
        intro s hV hE
        exact max_eq_right (sub_nonpos.mpr ((hs s hV hE).trans_le hxpos.le))
      have fmono : ∀ s ∈ V.powerset, ∀ t ∈ V.powerset, s ⊆ t → f s ≤ f t :=
        fun s hV t htV hst => max_le_max (sub_le_sub (hg s hV t htV hst) (le_refl (g x))) le_rfl
      have flt : (V.powerset.filter fun s => 0 < f s).card < n := by
        rw [← hcard]
        apply card_lt_card
        refine (ssubset_iff_of_subset ?_).mpr ⟨x, hx, ?_⟩
        · intro s h
          obtain ⟨hV, hpos⟩ := mem_filter.mp h
          have hgt : g x < g s := sub_pos.mp ((lt_max_iff.mp hpos).resolve_right (lt_irrefl _))
          exact mem_filter.mpr ⟨hV, hxpos.trans hgt⟩
        · simp [f]
      have hrest := ih _ flt f fnn fzero fmono rfl
      have hfirst := mul_nonneg hxpos.le (ht A hsub hup)
      refine (add_nonneg hrest hfirst).trans_eq ?_
      unfold A
      rw [mul_sum, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun s hV => ?_
      by_cases hpos : 0 < g s
      · have hle := hmin s (mem_filter.mpr ⟨hV, hpos⟩)
        rw [ite_eq_left hpos, show f s = g s - g x from max_eq_left (sub_nonneg.mpr hle)]
        ring
      · have hz := le_antisymm (not_lt.mp hpos) (hn s hV)
        rw [ite_eq_right hpos, show f s = 0 from max_eq_right (sub_nonpos.mpr (hz.trans_le hxpos.le))]
        simp [hz]
    · apply sum_nonneg
      intro s hV
      have hle : g s ≤ 0 :=
        not_lt.mp fun hpos => hA ⟨s, mem_filter.mpr ⟨hV, hpos⟩⟩
      rw [le_antisymm hle (hn s hV), zero_mul]

end Trigger
