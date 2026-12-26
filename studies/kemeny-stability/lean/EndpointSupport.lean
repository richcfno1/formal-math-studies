import Charging
import Endpoint

/-!
# Support restrictions at equality without any tour

If the excess is one, all nonzero terms of the centered forest identity
must vanish separately when the support contains no tour. Every rooted
realization then omits exactly one vertex. Comparing two such maps that
differ at a single vertex determines the possible incoming and outgoing
edges of the omitted vertex.
-/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
    {u i j z : V} {f g : V → V}

/-- Among maps using only positive entries, every map with a root
has a cycle on all but one vertex. -/
def OneShort (P : V → V → ℝ) : Prop :=
  ∀ f : V → V, (∀ i, 0 < P i (f i)) → (roots f).Nonempty →
    ∃ u, roots f = univ.erase u

theorem endpoint_saturation (hp : Law P) (hd : 0 < oneMass P)
    (hx : excess P = 1) (he : supported P = ∅) : OneShort P := by
  intro f hf hr
  have hnon (g : V → V) (_ : g ∈ univ) : 0 ≤ wt P g * cost 1 g := by
    simpa using outside_bound hp (show g ∉ supported P by simp [he]) 1
  have hsum := total_cost hd
  rw [hx] at hsum
  have hc := (sum_eq_zero_iff_of_nonneg hnon).mp hsum f (mem_univ _)
  have hw : 0 < wt P f := prod_pos fun x _ => hf x
  have hz := (mul_eq_zero.mp hc).resolve_left hw.ne'
  rw [cost, pairs_eq hr] at hz
  have hv : 0 < ((roots f).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hr)
  have heq : ((roots f).card : ℝ) + 1 = Fintype.card V := by
    apply mul_left_cancel₀ hv.ne'
    linarith
  have hcard : (roots f).card + 1 = Fintype.card V := by exact_mod_cast heq
  have hnot : roots f ≠ univ := (card_lt_iff_ne_univ _).mp (by omega)
  obtain ⟨u, hu⟩ := not_forall.mp (mt eq_univ_of_forall hnot)
  refine ⟨u, eq_of_subset_of_card_le (fun x hm =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hm hu, mem_univ x⟩) ?_⟩
  rw [card_erase_of_mem (mem_univ _), card_univ]
  omega

omit [Fintype V] in
theorem positive_change (hf : ∀ x, 0 < P x (f x)) (hij : 0 < P i j) :
    ∀ x, 0 < P x (change f i j x) := by
  intro x
  by_cases h : x = i
  · simpa [h] using hij
  · rw [change_ne h]
    exact hf x

theorem root_erase_iff (hf : roots f = univ.erase u) (x : V) :
    x ∈ roots f ↔ x ≠ u := by simp [hf]

/-- The sole vertex outside the cycle has no predecessor. -/
theorem missing_avoided (hf : roots f = univ.erase u) (hr : (roots f).Nonempty)
    (x : V) : f x ≠ u := by
  by_cases hx : x = u
  · subst x
    intro h
    obtain ⟨y, hy⟩ := hr
    have hz := root_closed_iff.mp hy {u} (singleton_nonempty _) (by simpa using h)
    exact (root_erase_iff hf y).mp hy (mem_singleton.mp hz)
  · exact (root_erase_iff hf _).mp (root_forward ((root_erase_iff hf _).mpr hx))

/-- Two rooted maps agreeing off a root and missing the same vertex
must be identical there too, since the cycle has no repeated targets. -/
theorem same_missing (hf : roots f = univ.erase u) (hi : i ≠ u)
    (hg : roots (change f i j) = univ.erase u) : j = f i := by
  have hfi := root_forward ((root_erase_iff hf i).mpr hi)
  have hgi : f i ∈ roots (change f i j) := by rwa [hg, ← hf]
  obtain ⟨x, hx, he⟩ := mem_image.mp (roots_subset_image _ hgi)
  by_cases h : x = i
  · simpa [h] using he
  · rw [hg, ← hf] at hx
    rw [change_ne h] at he
    exact (h (roots_injOn _ hx ((root_erase_iff hf _).mpr hi) he)).elim

/-- An edge to the omitted vertex forces its outgoing edge. The new
cycle omits the old successor, so the successor after it needs a new
predecessor. -/
theorem switch_missing (hf : roots f = univ.erase u) (hi : i ≠ u)
    (hg : roots (change f i u) = univ.erase z) : f u = f (f i) := by
  have hri := (root_erase_iff hf i).mpr hi
  have hgi := keep_root hri u
  have hgu : u ∈ roots (change f i u) := by simpa using root_forward hgi
  have hz : z ≠ u := ((root_erase_iff hg _).mp hgu).symm
  obtain ⟨x, _, hx⟩ := mem_image.mp
    (roots_subset_image f ((root_erase_iff hf z).mpr hz))
  have hxi : x = i := by
    by_contra h
    apply missing_avoided hg ⟨i, hgi⟩ x
    rwa [change_ne h]
  subst x
  subst z
  have hnext : f (f i) ∈ roots (change f i u) := by
    apply (root_erase_iff hg _).mpr
    intro he
    exact (root_erase_iff hg _).mp hgi (roots_injOn f (root_forward hri) hri he).symm
  obtain ⟨y, hy, he⟩ := mem_image.mp (roots_subset_image _ hnext)
  have hyi : y ≠ i := by
    intro h
    subst y
    rw [change_self] at he
    exact (root_erase_iff hf _).mp (root_forward (root_forward hri)) he.symm
  rw [change_ne hyi] at he
  by_cases hyu : y = u
  · exact hyu ▸ he
  · have heq := roots_injOn f ((root_erase_iff hf y).mpr hyu) (root_forward hri) he
    exact ((root_erase_iff hg _).mp hy heq).elim

/-- No chord between vertices of the long cycle is possible. -/
theorem OneShort.no_chord (hs : OneShort P) (hf : roots f = univ.erase u)
    (hw : ∀ x, 0 < P x (f x)) (hi : i ≠ u) (hj : j ≠ u) (hij : 0 < P i j) :
    j = f i := by
  have hr := (root_erase_iff hf i).mpr hi
  obtain ⟨z, hz⟩ := hs _ (positive_change hw hij) ⟨i, keep_root hr j⟩
  have he : z = u := by
    by_contra h
    have hm := (root_erase_iff hz u).mpr (Ne.symm h)
    obtain ⟨x, _, hx⟩ := mem_image.mp (roots_subset_image _ hm)
    by_cases he : x = i
    · exact hj (by simpa [he] using hx)
    · exact missing_avoided hf ⟨i, hr⟩ x (by rwa [change_ne he] at hx)
  exact same_missing hf hi (he ▸ hz)

/-- Every positive two-step path through the omitted vertex must
rejoin the long cycle two steps after its starting point. -/
theorem OneShort.rejoin (hs : OneShort P) (hf : roots f = univ.erase u)
    (hw : ∀ x, 0 < P x (f x)) (hi : i ≠ u) (hj : j ≠ u)
    (hin : 0 < P i u) (hout : 0 < P u j) : j = f (f i) := by
  have hri := (root_erase_iff hf _).mpr hi
  have hmiss := missing_avoided hf ⟨i, hri⟩
  have hg := (change_leaf hmiss hj).trans hf
  have hr := (root_erase_iff hg i).mpr hi
  obtain ⟨z, hz⟩ := hs _ (positive_change (positive_change hw hout) hin) ⟨i, keep_root hr u⟩
  simpa only [change_self, change_ne hi, change_ne (hmiss i)] using switch_missing hg hi hz

end Kemeny
