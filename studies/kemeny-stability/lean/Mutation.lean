import Base

/-!
Changing a single successor in a tour gives a map whose roots are neither
empty nor all vertices. The changed row can be recovered even when the
original tour is unknown: it is the root among two colliding predecessors.
-/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {f g : V → V}

omit [DecidableEq V] in
theorem root_closed_iff {x : V} : x ∈ roots f ↔
    ∀ T : Finset V, T.Nonempty → (∀ i ∈ T, f i ∈ T) → x ∈ T := by
  simp [mem_roots, Hits]

omit [DecidableEq V] in
theorem root_forward {x : V} (hx : x ∈ roots f) : f x ∈ roots f :=
  root_closed_iff.mpr fun T ht hc => hc _ (root_closed_iff.mp hx T ht hc)

/-- Redirect the successor of vertex `i` to `j`. -/
def change (f : V → V) (i j : V) : V → V := Function.update f i j

omit [Fintype V] in
@[simp] theorem change_self (f : V → V) (i j : V) : change f i j i = j :=
  Function.update_self ..

omit [Fintype V] in
theorem change_ne {x i : V} (h : x ≠ i) (f : V → V) (j : V) :
    change f i j x = f x := Function.update_of_ne h _ _

/-- Redirecting a root preserves that root. -/
theorem keep_root {i : V} (hi : i ∈ roots f) (j : V) : i ∈ roots (change f i j) := by
  refine root_closed_iff.mpr fun T ht hc => ?_
  by_contra h
  apply h
  apply root_closed_iff.mp hi _ ht
  intro x hx
  rw [← change_ne (ne_of_mem_of_not_mem hx h) f j]
  exact hc _ hx

/-- The image of the roots is itself a closed set. Hence every root
has a predecessor in the roots, and finiteness gives injectivity there. -/
theorem roots_subset_image (f : V → V) : roots f ⊆ (roots f).image f := by
  intro x hx
  apply root_closed_iff.mp hx _ ⟨f x, mem_image_of_mem _ hx⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem _ (root_forward hz)

theorem roots_injOn (f : V → V) : Set.InjOn f (roots f : Set V) :=
  card_image_iff.mp (le_antisymm card_image_le (card_le_card (roots_subset_image f)))

theorem Tour.bijective (hf : Tour f) : Function.Bijective f := by
  have allRoots (x : V) : x ∈ roots f := hf.symm ▸ mem_univ x
  refine ⟨fun x y hxy => roots_injOn f (allRoots x) (allRoots y) hxy, fun y => ?_⟩
  obtain ⟨x, _, h⟩ := mem_image.mp (roots_subset_image f (allRoots y))
  exact ⟨x, h⟩

theorem change_root (hf : Tour f) (i j : V) : i ∈ roots (change f i j) :=
  keep_root (hf.symm ▸ mem_univ i) j

/-- The original successor has lost its only incoming edge. -/
theorem change_omits {i j : V} (hf : Tour f) (h : j ≠ f i) : f i ∉ roots (change f i j) := by
  intro hi
  obtain ⟨x, _, hx⟩ := mem_image.mp (roots_subset_image _ hi)
  by_cases he : x = i
  · subst x
    exact h ((change_self _ _ _).symm.trans hx)
  · exact he (hf.bijective.1 ((change_ne he _ _).symm.trans hx))

theorem change_bounds (hf : Tour f) (i j : V) (h : j ≠ f i) :
    0 < (roots (change f i j)).card ∧ (roots (change f i j)).card < Fintype.card V := by
  exact ⟨card_pos.mpr ⟨i, change_root hf i j⟩, card_lt_univ_of_notMem (change_omits hf h)⟩

/-- Single-row changes from all tours together have no collisions. -/
theorem change_inj {i j k l : V} (hf : Tour f) (hg : Tour g) (h : j ≠ f i)
    (h' : l ≠ g k) (he : change f i j = change g k l) :
    f = g ∧ i = k ∧ j = l := by
  obtain ⟨p, hp⟩ := hf.bijective.2 j
  have hpi : p ≠ i := fun e => h (hp.symm.trans (congrArg f e))
  have coll : change f i j p = change f i j i := by rw [change_ne hpi, hp, change_self]
  have hik : i = k := by
    by_contra hne
    have hpk : p = k := by
      by_contra hpk
      rw [he, change_ne hpk, change_ne hne] at coll
      exact hpi (hg.bijective.1 coll)
    subst p
    have hk : k ∈ roots (change f i j) := he.symm ▸ change_root hg k l
    exact hpi (roots_injOn _ hk (change_root hf i j) coll)
  subst k
  have same (x : V) (hx : x ≠ i) : f x = g x := by
    rw [← change_ne hx f j, he, change_ne hx]
  have hji : j = l := by rw [← change_self f i j, he, change_self]
  refine ⟨?_, rfl, hji⟩
  funext x
  by_cases hx : x = i
  · subst x
    obtain ⟨y, hy⟩ := hf.bijective.2 (g i)
    by_cases hyi : y = i
    · exact hyi ▸ hy
    · exact (hyi (hg.bijective.1 ((same y hyi).symm.trans hy))).elim
  · exact same x hx

end Kemeny
