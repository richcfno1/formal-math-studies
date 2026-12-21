import Model
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The law of ordered expansion

For a fixed closed row, expose the coordinates from least to greatest.
A marked position of that row uses a fair bit. Every other position
retains its original value. We sum the resulting products by eliminating
the greatest coordinate first.
-/

namespace Trigger

open Finset

noncomputable section

variable {α : Type} [LinearOrder α]

/-- Partition the subsets by the presence of one fresh coordinate. -/
theorem law_split (t : Finset α) {k : α} (hk : k ∉ t) (g : Finset α → ℝ) :
    (∑ s ∈ (insert k t).powerset, g s) = ∑ s ∈ t.powerset, (g s + g (insert k s)) := by
  have hdis : Disjoint t.powerset (t.powerset.image (insert k)) := by
    refine disjoint_left.mpr ?_
    intro s hs h
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact hk (mem_powerset.mp hs (mem_insert_self k u))
  have hinj : Set.InjOn (fun u : Finset α => insert k u) ↑t.powerset := by
    intro u hu v hv he
    have he' := congrArg (fun s : Finset α => s.erase k) he
    simpa only [erase_insert (notMem_mono (mem_powerset.mp hu) hk),
      erase_insert (notMem_mono (mem_powerset.mp hv) hk)] using he'
  rw [powerset_insert, sum_union hdis, sum_image hinj, sum_add_distrib]

variable [Fintype α] {C : Finset α → Finset α}

/-- A single factor in the probability of generating the row s from x. -/
def chance (C : Finset α → Finset α) (x s : Finset α) (j : α) : ℝ :=
  if j ∈ x ∧ j ∈ marks C s x then 1 / 2
  else if j ∈ s ↔ j ∈ x then 1 else 0

/-- The product of the factors on a set of coordinates. -/
def pathMass (C : Finset α → Finset α) (x t s : Finset α) : ℝ :=
  ∏ j ∈ t, chance C x s j

/-- Signed contribution of the chosen position when its bit is fair. -/
def deviation (C : Finset α → Finset α) (x s : Finset α) (j : α) : ℝ :=
  if j ∈ x ∧ j ∈ marks C s x then (if j ∈ s then 1 else -1) else 0

theorem law_mark_iff (C : Finset α → Finset α) (x s : Finset α) (j : α) :
    j ∈ marks C s x ↔ j ∈ C (before s x j) :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ j, h⟩⟩

/-- Decisions only use earlier bits of the new row. -/
theorem law_mark_insert (C : Finset α → Finset α) (x s : Finset α) {j k : α} (hj : j ≤ k) :
    j ∈ marks C (insert k s) x ↔ j ∈ marks C s x := by
  rw [law_mark_iff, law_mark_iff]
  unfold before
  rw [filter_insert, ite_eq_right (not_lt.mpr hj)]

theorem law_chance_insert (C : Finset α → Finset α) (x s : Finset α) {j k : α} (hj : j < k) :
    chance C x (insert k s) j = chance C x s j := by
  simp only [chance, law_mark_insert C x s hj.le, mem_insert, hj.ne, false_or]

theorem law_path_insert (C : Finset α → Finset α) (x t s : Finset α) {k : α}
    (hk : ∀ j ∈ t, j < k) :
    pathMass C x t (insert k s) = pathMass C x t s :=
  prod_congr rfl fun j hj => law_chance_insert C x s (hk j hj)

/-- Adding the two continuations recovers the mass of their common prefix. -/
theorem law_path_add (C : Finset α → Finset α) (x t s : Finset α) {k : α}
    (hk : ∀ j ∈ t, j < k) (hs : s ⊆ t) :
    pathMass C x (insert k t) s + pathMass C x (insert k t) (insert k s) =
      pathMass C x t s := by
  have hkt : k ∉ t := fun h => (hk k h).false
  have hks : k ∉ s := notMem_mono hs hkt
  have hp : chance C x s k + chance C x (insert k s) k = 1 := by
    by_cases hx : k ∈ x <;> by_cases hm : k ∈ marks C s x <;>
      norm_num [chance, law_mark_insert C x s (le_refl k), hx, hm, hks]
  unfold pathMass
  rw [prod_insert hkt, prod_insert hkt]
  change chance C x s k * pathMass C x t s +
    chance C x (insert k s) k * pathMass C x t (insert k s) = pathMass C x t s
  rw [law_path_insert C x t s hk, ← add_mul, hp, one_mul]

theorem law_total (C : Finset α → Finset α) (x t : Finset α) :
    (∑ s ∈ t.powerset, pathMass C x t s) = 1 := by
  induction t using Finset.induction_on_max with
  | empty => simp [pathMass]
  | insert k t hk ih =>
    have hkt : k ∉ t := fun h => (hk k h).false
    rw [law_split t hkt]
    exact (sum_congr rfl fun s hs => law_path_add C x t s hk (mem_powerset.mp hs)).trans ih

/-- If the last exposed bit is marked, its two signed contributions cancel. -/
theorem law_last_cancel (C : Finset α → Finset α) (x t s : Finset α) {k : α}
    (hk : ∀ j ∈ t, j < k) (hs : s ⊆ t) :
    pathMass C x (insert k t) s * deviation C x s k +
      pathMass C x (insert k t) (insert k s) * deviation C x (insert k s) k = 0 := by
  have hkt : k ∉ t := fun h => (hk k h).false
  have hks : k ∉ s := notMem_mono hs hkt
  unfold pathMass
  rw [prod_insert hkt, prod_insert hkt]
  change chance C x s k * pathMass C x t s * deviation C x s k +
    chance C x (insert k s) k * pathMass C x t (insert k s) *
      deviation C x (insert k s) k = 0
  rw [law_path_insert C x t s hk]
  simp only [chance, deviation, law_mark_insert C x s (le_refl k), mem_insert_self,
    hks, ite_true, ite_false]
  by_cases hm : k ∈ x ∧ k ∈ marks C s x
  · simp only [ite_eq_left hm]
    ring
  · simp [hm]

theorem law_fair (C : Finset α → Finset α) (x t : Finset α) (j : α) (hj : j ∈ t) :
    (∑ s ∈ t.powerset, pathMass C x t s * deviation C x s j) = 0 := by
  induction t using Finset.induction_on_max with
  | empty => exact (notMem_empty j hj).elim
  | insert k t hk ih =>
    have hkt : k ∉ t := fun h => (hk k h).false
    rw [law_split t hkt]
    rcases mem_insert.mp hj with rfl | hj
    · exact sum_eq_zero fun s hs => law_last_cancel C x t s hk (mem_powerset.mp hs)
    · refine Eq.trans ?_ (ih hj)
      refine sum_congr rfl fun s hs => ?_
      have hjk := hk j hj
      have he : deviation C x (insert k s) j = deviation C x s j := by
        simp only [deviation, law_mark_insert C x s hjk.le, mem_insert, hjk.ne, false_or]
      rw [he, ← add_mul, law_path_add C x t s hk (mem_powerset.mp hs)]

/-- Omitting an element of the closure creates a mark at that position. -/
theorem law_missing_mark (h : ClosedMap C) {s : Finset α} {j : α}
    (hj : j ∈ C s) (hs : j ∉ s) : j ∈ marks C s (C s) := by
  rw [law_mark_iff]
  refine h.2.1 s (before s (C s) j) ?_ hj
  intro k hk
  have hne : k ≠ j := fun he => hs (he ▸ hk)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mem_union_left _ (mem_filter.mpr ⟨hk, hlt⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h.1 s hk, hgt⟩)

theorem law_marks_sub (h : ClosedMap C) (s : Finset α) :
    marks C s (C s) ⊆ C s := by
  intro j hj
  have hb : before s (C s) j ⊆ C s := by
    intro k hk
    rcases mem_union.mp hk with h1 | h2
    · exact h.1 s (mem_filter.mp h1).1
    · exact (mem_filter.mp h2).1
  have hm := h.2.1 _ _ hb ((law_mark_iff C (C s) s j).1 hj)
  rwa [h.2.2] at hm

/-- Every factor on the correct path is one or one half. -/
theorem law_on_path (h : ClosedMap C) (s : Finset α) :
    pathMass C (C s) univ s = wt C s := by
  have he (j : α) : chance C (C s) s j =
      if j ∈ flags C s then (1 / 2 : ℝ) else 1 := by
    unfold chance flags
    by_cases hj : j ∈ marks C s (C s)
    · simp only [hj, law_marks_sub h s hj, and_self, ite_true]
    · have heq : j ∈ s ↔ j ∈ C s := by
        refine ⟨fun hjs => h.1 s hjs, ?_⟩
        intro hjc
        by_contra hjs
        exact hj (law_missing_mark h hjc hjs)
      rw [ite_eq_right (fun h' => hj h'.2), ite_eq_left heq, ite_eq_right hj]
  unfold pathMass wt
  simp only [he, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, div_pow, one_pow]

/-- A nonzero path starting at a closed row determines that row uniquely.
A greatest point missing from the closure would have to be unmarked. -/
theorem law_path_unique (h : ClosedMap C) {x s : Finset α} (hx : C x = x)
    (hp : pathMass C x univ s ≠ 0) : x = C s := by
  have nz (j : α) : chance C x s j ≠ 0 :=
    prod_ne_zero_iff.mp hp j (mem_univ j)
  have hs : s ⊆ x := by
    intro j hj
    by_contra hjx
    exact nz j (by simp [chance, hjx, hj])
  have hc : C s ⊆ x := by
    have he := h.2.1 _ _ hs
    rwa [hx] at he
  refine Subset.antisymm ?_ hc
  by_contra hbad
  have hne : (x \ C s).Nonempty := sdiff_nonempty.mpr hbad
  let j := (x \ C s).max' hne
  have hj : j ∈ x \ C s := max'_mem _ hne
  obtain ⟨hjx, hjc⟩ := mem_sdiff.mp hj
  have hjs : j ∉ s := notMem_mono (h.1 s) hjc
  have hb : before s x j ⊆ C s := by
    intro k hk
    rcases mem_union.mp hk with h1 | h2
    · exact h.1 s (mem_filter.mp h1).1
    · obtain ⟨hkx, hjk⟩ := mem_filter.mp h2
      by_contra hkc
      exact hjk.not_ge (le_max' (x \ C s) k (mem_sdiff.mpr ⟨hkx, hkc⟩))
  have hm : j ∉ marks C s x := by
    intro hjm
    have hj' := h.2.1 _ _ hb ((law_mark_iff C x s j).1 hjm)
    rw [h.2.2] at hj'
    exact hjc hj'
  exact nz j (by simp [chance, hm, hjs, hjx])

/-- Summing each path against its starting row or against its closure
gives the same finite sum. -/
theorem law_sum_paths (h : ClosedMap C) (f : Finset α → Finset α → ℝ) :
    (∑ x ∈ rows C, ∑ s : Finset α, pathMass C x univ s * f s x) =
      ∑ s : Finset α, wt C s * f s (C s) := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (C s)]
  · rw [law_on_path h]
  · intro x hx hne
    have hz : pathMass C x univ s = 0 := by
      by_contra hp
      exact hne (law_path_unique h (mem_filter.mp hx).2 hp)
    rw [hz, zero_mul]
  · intro hn
    exact (hn (mem_filter.mpr ⟨mem_univ _, h.2.2 s⟩)).elim

theorem mass_identity (h : ClosedMap C) (f : Finset α → ℝ) :
    (∑ s : Finset α, wt C s * f (C s)) = ∑ x ∈ rows C, f x := by
  rw [← law_sum_paths h (fun _ x => f x)]
  refine sum_congr rfl fun x _ => ?_
  have ht := law_total C x univ
  rw [powerset_univ] at ht
  rw [← sum_mul, ht, one_mul]

theorem law_deviation_sum (h : ClosedMap C) (a : Finset α → ℝ) (j : α) :
    (∑ s : Finset α, mass C a s * deviation C (C s) s j) = 0 := by
  simp only [mass, mul_assoc]
  rw [← law_sum_paths h (fun s x => a x * deviation C x s j)]
  refine sum_eq_zero fun x _ => ?_
  have ht := law_fair C x univ j (mem_univ j)
  rw [powerset_univ] at ht
  simp_rw [mul_left_comm (pathMass C x univ _) (a x), ← mul_sum, ht, mul_zero]

theorem law_event_iff (C : Finset α → Finset α) (s : Finset α) (j : α) :
    s ∈ event C j ↔ j ∉ s ∧ j ∈ C s := by
  rw [event, mem_filter, mem_powerset, subset_erase]
  simp

/-- At a marked position a missing bit contributes minus one, and a present
bit contributes plus one. A missing marked bit is exactly the stated event. -/
theorem law_signed_weight (h : ClosedMap C) (a : Finset α → ℝ) (s : Finset α) (j : α) :
    mass C a s * deviation C (C s) s j =
      mass C a s * bit (flags C s) j - 2 * (if s ∈ event C j then mass C a s else 0) := by
  by_cases hm : j ∈ marks C s (C s)
  · have hj := law_marks_sub h s hm
    by_cases hs : j ∈ s <;>
      simp [deviation, bit, flags, law_event_iff, hs, hj, hm]
    ring
  · have he : s ∉ event C j := by
      intro hmem
      obtain ⟨hs, hj⟩ := (law_event_iff C s j).1 hmem
      exact hm (law_missing_mark h hj hs)
    simp [deviation, bit, flags, hm, he]

/-- Marked bits remain fair for arbitrary real weights on the original rows. -/
theorem balanced (h : ClosedMap C) (a : Finset α → ℝ) (j : α) :
    (∑ s : Finset α, mass C a s * bit (flags C s) j) =
      2 * ∑ s ∈ event C j, mass C a s := by
  have hz := law_deviation_sum h a j
  simp only [law_signed_weight h a, sum_sub_distrib, ← mul_sum, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sub_eq_zero] at hz
  exact hz

end
end Trigger
