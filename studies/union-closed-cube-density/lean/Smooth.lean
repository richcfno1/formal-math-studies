import SmoothBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Making a function increasing one edge direction at a time

Both entries of a decreasing pair are moved to their arithmetic mean.
An increasing pair is left unchanged. This preserves total mass and
cannot increase the sum of positive differences in any direction.
-/

namespace Trigger

open Finset
noncomputable section

def pairLo (x y : ℝ) : ℝ := min x ((x + y) / 2)

def pairHi (x y : ℝ) : ℝ := max y ((x + y) / 2)

theorem pairLo_mono {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    pairLo x y ≤ pairLo u v :=
  min_le_min hx (by linarith)

theorem pairHi_mono {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    pairHi x y ≤ pairHi u v :=
  max_le_max hy (by linarith)

theorem pair_sorted (x y : ℝ) : pairLo x y ≤ pairHi x y :=
  (min_le_right _ _).trans (le_max_right _ _)

theorem pair_sum (x y : ℝ) : pairLo x y + pairHi x y = x + y := by
  unfold pairLo pairHi
  rcases le_total x y with h | h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith : (x + y) / 2 ≤ y)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

theorem pair_diff (x y : ℝ) :
    max (pairHi x y - pairLo x y) 0 = max (y - x) 0 := by
  unfold pairLo pairHi
  rcases le_total x y with h | h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith : (x + y) / 2 ≤ y)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith : y ≤ (x + y) / 2),
      sub_self, max_self, max_eq_right (by linarith)]

/-- Both transformed pairs are dominated by the transform of their
coordinatewise maximum. -/
theorem pair_contract (x y u v : ℝ) :
    max (pairLo x y - pairLo u v) 0 + max (pairHi x y - pairHi u v) 0 ≤
    max (x - u) 0 + max (y - v) 0 := by
  have hx := le_max_left x u
  have hu := le_max_right x u
  have hy := le_max_left y v
  have hv := le_max_right y v
  have hl := max_le (sub_le_sub (pairLo_mono hx hy) (le_refl (pairLo u v)))
    (sub_nonneg.mpr (pairLo_mono hu hv))
  have hh := max_le (sub_le_sub (pairHi_mono hx hy) (le_refl (pairHi u v)))
    (sub_nonneg.mpr (pairHi_mono hu hv))
  have hm : max x u ≤ max (x - u) 0 + u :=
    max_le (by linarith [le_max_left (x - u) 0]) (by linarith [le_max_right (x - u) 0])
  have hn : max y v ≤ max (y - v) 0 + v :=
    max_le (by linarith [le_max_left (y - v) 0]) (by linarith [le_max_right (y - v) 0])
  linarith only [hl, hh, hm, hn, pair_sum (max x u) (max y v), pair_sum u v]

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

def levelPair (i : α) (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  if i ∈ s then pairHi (f (s.erase i)) (f s)
  else pairLo (f s) (f (insert i s))

theorem levelPair_lo (i : α) (f : Finset α → ℝ) {s : Finset α} (h : i ∉ s) :
    levelPair i f s = pairLo (f s) (f (insert i s)) := by
  simp [levelPair, h]

theorem levelPair_hi (i : α) (f : Finset α → ℝ) {s : Finset α} (h : i ∉ s) :
    levelPair i f (insert i s) = pairHi (f s) (f (insert i s)) := by
  simp [levelPair, erase_insert h]

theorem levelPair_nonneg {V : Finset α} {f : Finset α → ℝ} {i : α}
    (hi : i ∈ V) (hn : ∀ s ∈ V.powerset, 0 ≤ f s) :
    ∀ s ∈ V.powerset, 0 ≤ levelPair i f s := by
  intro s hs
  have h := hn s hs
  have h' := hn (insert i s) (mem_powerset.mpr (insert_subset hi (mem_powerset.mp hs)))
  unfold levelPair
  split
  · exact h.trans (le_max_left _ _)
  · exact le_min h (by linarith)

theorem levelPair_support {V : Finset α} {E : Finset (Finset α)} {f : Finset α → ℝ}
    {i : α} (hi : i ∈ V)
    (hu : ∀ s ∈ E, ∀ t ∈ V.powerset, s ⊆ t → t ∈ E)
    (hn : ∀ s ∈ V.powerset, 0 ≤ f s)
    (hs : ∀ s ∈ V.powerset, s ∉ E → f s = 0) :
    ∀ s ∈ V.powerset, s ∉ E → levelPair i f s = 0 := by
  intro s h he
  have he' : s.erase i ∉ E := fun h' => he (hu _ h' _ h (erase_subset i s))
  have h' := mem_powerset.mpr ((erase_subset i s).trans (mem_powerset.mp h))
  have hnn := levelPair_nonneg hi hn s h
  apply le_antisymm _ hnn
  unfold levelPair
  split
  · simp [pairHi, hs _ h' he', hs _ h he]
  · exact (min_le_left _ _).trans (hs _ h he).le

theorem levelPair_sum {V : Finset α} {i : α} (hi : i ∈ V) (f : Finset α → ℝ) :
    (∑ s ∈ V.powerset, levelPair i f s) = ∑ s ∈ V.powerset, f s := by
  rw [← insert_erase hi, law_split _ (notMem_erase i V), law_split _ (notMem_erase i V)]
  refine sum_congr rfl fun s h => ?_
  have hn := (subset_erase.mp (mem_powerset.mp h)).2
  rw [levelPair_lo _ _ hn, levelPair_hi _ _ hn, pair_sum]

theorem jump_self (V : Finset α) (i : α) (f : Finset α → ℝ) :
    jump V (levelPair i f) i = jump V f i := by
  unfold jump
  refine sum_congr rfl fun s h => ?_
  have hn := (subset_erase.mp (mem_powerset.mp h)).2
  rw [levelPair_lo _ _ hn, levelPair_hi _ _ hn, pair_diff]

theorem jump_levelPair {V : Finset α} {i : α} (hi : i ∈ V) (f : Finset α → ℝ) (j : α) :
    jump V (levelPair i f) j ≤ jump V f j := by
  by_cases h : i = j
  · subst j
    exact (jump_self _ _ _).le
  have hv : i ∈ V.erase j := mem_erase.mpr ⟨h, hi⟩
  unfold jump
  rw [← insert_erase hv, law_split _ (notMem_erase i (V.erase j)),
      law_split _ (notMem_erase i (V.erase j))]
  refine sum_le_sum fun s hs => ?_
  have hn := (subset_erase.mp (mem_powerset.mp hs)).2
  have hn' : i ∉ insert j s := fun hx => (mem_insert.mp hx).elim h hn
  rw [insert_comm j i s, levelPair_lo _ _ hn', levelPair_hi _ _ hn',
      levelPair_lo _ _ hn, levelPair_hi _ _ hn]
  exact pair_contract _ _ _ _

/-- A function is increasing on the processed axes if it is increasing
between any two sets which differ only on those axes. -/
def increasingOnAxes (K : Finset α) (f : Finset α → ℝ) : Prop :=
  ∀ s t : Finset α, s ⊆ t → (∀ j ∈ t, j ∉ s → j ∈ K) → f s ≤ f t

theorem levelPair_form (i : α) (f : Finset α → ℝ) (s : Finset α) :
    levelPair i f s =
      if i ∈ s then pairHi (f (s.erase i)) (f (insert i s))
      else pairLo (f (s.erase i)) (f (insert i s)) := by
  by_cases hi : i ∈ s
  · simp [levelPair, hi, insert_eq_of_mem hi]
  · simp [levelPair, hi]

theorem levelPair_axes {K : Finset α} {f : Finset α → ℝ} (i : α)
    (h : increasingOnAxes K f) : increasingOnAxes (insert i K) (levelPair i f) := by
  intro s t hst hk
  have hl : f (s.erase i) ≤ f (t.erase i) := by
    refine h _ _ (erase_subset_erase _ hst) fun j hj hs => ?_
    obtain ⟨hne, ht⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hk j ht (fun hj => hs (mem_erase.mpr ⟨hne, hj⟩)))).resolve_left hne
  have hu : f (insert i s) ≤ f (insert i t) := by
    refine h _ _ (insert_subset_insert _ hst) fun j hj hs => ?_
    have hne : j ≠ i := fun e => hs (mem_insert.mpr (.inl e))
    exact (mem_insert.mp (hk j ((mem_insert.mp hj).resolve_left hne)
      (fun hj => hs (mem_insert_of_mem hj)))).resolve_left hne
  rw [levelPair_form, levelPair_form i f t]
  by_cases his : i ∈ s
  · rw [ite_eq_left his, ite_eq_left (hst his)]
    exact pairHi_mono hl hu
  rw [ite_eq_right his]
  by_cases hit : i ∈ t
  · rw [ite_eq_left hit]
    exact (pairLo_mono hl hu).trans (pair_sorted _ _)
  · rw [ite_eq_right hit]
    exact pairLo_mono hl hu

/-- Process each coordinate once. The upper set need not be the exact
support of the starting function. -/
theorem smooth (V : Finset α) (E : Finset (Finset α)) (f : Finset α → ℝ)
    (hu : ∀ s ∈ E, ∀ t ∈ V.powerset, s ⊆ t → t ∈ E)
    (hn : ∀ s ∈ V.powerset, 0 ≤ f s)
    (hs : ∀ s ∈ V.powerset, s ∉ E → f s = 0) :
    ∃ g : Finset α → ℝ, (∀ s ∈ V.powerset, 0 ≤ g s) ∧
      (∀ s ∈ V.powerset, s ∉ E → g s = 0) ∧
      (∀ s ∈ V.powerset, ∀ t ∈ V.powerset, s ⊆ t → g s ≤ g t) ∧
      (∑ s ∈ V.powerset, g s) = (∑ s ∈ V.powerset, f s) ∧
      (∀ i ∈ V, jump V g i ≤ jump V f i) := by
  have step (K : Finset α) (hK : K ⊆ V) :
      ∃ g : Finset α → ℝ, (∀ s ∈ V.powerset, 0 ≤ g s) ∧
        (∀ s ∈ V.powerset, s ∉ E → g s = 0) ∧ increasingOnAxes K g ∧
        (∑ s ∈ V.powerset, g s) = (∑ s ∈ V.powerset, f s) ∧
        (∀ i ∈ V, jump V g i ≤ jump V f i) := by
    induction K using Finset.induction_on with
    | empty =>
      refine ⟨f, hn, hs, ?_, rfl, fun _ _ => le_rfl⟩
      intro s t hst hdiff
      have hts : t ⊆ s := by
        intro j hj
        by_contra h
        exact notMem_empty j (hdiff j hj h)
      exact (congrArg f (Subset.antisymm hst hts)).le
    | insert i K _ ih =>
      obtain ⟨hi, hK⟩ := insert_subset_iff.mp hK
      obtain ⟨g, gn, gs, ga, gm, gj⟩ := ih hK
      exact ⟨levelPair i g, levelPair_nonneg hi gn, levelPair_support hi hu gn gs,
        levelPair_axes i ga, (levelPair_sum hi g).trans gm,
        fun j hj => (jump_levelPair hi g j).trans (gj j hj)⟩
  obtain ⟨g, gn, gs, ga, gm, gj⟩ := step V (Subset.refl V)
  exact ⟨g, gn, gs, fun s _ t ht hst => ga s t hst (fun _ hj _ => mem_powerset.mp ht hj),
    gm, gj⟩

end
end Trigger
