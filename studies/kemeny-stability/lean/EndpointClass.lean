import EndpointSupport

/-!
# All irreducible endpoint cases without a tour

Strong connectivity supplies a way to enter the single vertex missing
from the long cycle. The support restrictions force that entrance to be
unique, and the exit forced. Splicing the vertex into the cyclic order
recovers the tour used in the two-copy construction.
-/

namespace Kemeny

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
    {u i j : V} {f : V → V}

omit [DecidableEq V] in
theorem positive_tree (hp : Law P) (hir : Irreducible P) (r : V) :
    ∃ g : V → V, (∀ x, 0 < P x (g x)) ∧ r ∈ roots g := by
  obtain ⟨g, hw, hr⟩ := select_tree hp (fun x => hir x r)
  exact ⟨g, fun x => lt_of_le_of_ne (hp.1 x _)
    (prod_ne_zero_iff.mp hw.ne' x (mem_univ _)).symm, hr⟩

theorem OneShort.no_loop (hs : OneShort P) (hn : 3 ≤ Fintype.card V)
    (hp : Law P) (hir : Irreducible P) (x : V) : ¬ 0 < P x x := by
  intro h
  obtain ⟨g, hw, hr⟩ := positive_tree hp hir x
  obtain ⟨z, hz⟩ := hs _ (positive_change hw h) ⟨x, keep_root hr x⟩
  have hsub : roots (change g x x) ⊆ {x} := by
    intro y hy
    exact root_closed_iff.mp hy _ (singleton_nonempty x) (by simp)
  have hc := card_le_card hsub
  rw [hz, card_erase_of_mem (mem_univ _), card_univ, card_singleton] at hc
  omega

/-- The only freedom in a positive row is at the unique entrance to
the omitted vertex. -/
theorem OneShort.branches (hs : OneShort P) (hn : 3 ≤ Fintype.card V)
    (hp : Law P) (hir : Irreducible P) (hf : roots f = univ.erase u)
    (hw : ∀ x, 0 < P x (f x)) :
    ∃ i, i ≠ u ∧ 0 < P i u ∧ f u = f (f i) ∧
      ∀ x y, 0 < P x y → y = f x ∨ (x = i ∧ y = u) := by
  have hloop := hs.no_loop hn hp hir
  obtain ⟨g, hg, hu⟩ := positive_tree hp hir u
  obtain ⟨i, _, hi⟩ := mem_image.mp (roots_subset_image _ hu)
  have hin : 0 < P i u := hi ▸ hg i
  have hiu : i ≠ u := fun e => hloop u (e ▸ hin)
  have hri := (root_erase_iff hf _).mpr hiu
  have hmiss := missing_avoided hf ⟨i, hri⟩
  have hsucc := hs.rejoin hf hw hiu (hmiss u) hin (hw u)
  refine ⟨i, hiu, hin, hsucc, fun x y hxy => ?_⟩
  by_cases hxu : x = u
  · subst x
    have hyu : y ≠ u := fun e => hloop u (e ▸ hxy)
    exact Or.inl ((hs.rejoin hf hw hiu hyu hin hxy).trans hsucc.symm)
  by_cases hyu : y = u
  · subst y
    have hxr := (root_erase_iff hf _).mpr hxu
    have he := (hs.rejoin hf hw hxu (hmiss u) hxy (hw u)).symm.trans hsucc
    have he' := roots_injOn f (root_forward hxr) (root_forward hri) he
    exact Or.inr ⟨roots_injOn f hxr hri he', rfl⟩
  · exact Or.inl (hs.no_chord hf hw hxu hyu hxy)

/-- Splice the missing vertex between `i` and its successor. -/
theorem splice_tour (hf : roots f = univ.erase u) (hi : i ≠ u) :
    Tour (change (change f i u) u (f i)) := by
  let g := change (change f i u) u (f i)
  have hri := (root_erase_iff hf _).mpr hi
  have hmiss := missing_avoided hf ⟨i, hri⟩
  have gi : g i = u := by simp [g, change_ne hi]
  have gu : g u = f i := change_self _ _ _
  refine eq_univ_of_forall fun y => root_closed_iff.mpr fun T ht hc => ?_
  have ht' : (T.erase u).Nonempty := by
    obtain ⟨x, hx⟩ := ht
    by_cases h : x = u
    · subst x
      exact ⟨f i, mem_erase.mpr ⟨hmiss i, gu ▸ hc u hx⟩⟩
    · exact ⟨x, mem_erase.mpr ⟨h, hx⟩⟩
  have stable : ∀ x ∈ T.erase u, f x ∈ T.erase u := by
    intro x hx
    obtain ⟨hxu, hxt⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨hmiss x, ?_⟩
    have hxg : g x ∈ T := hc x hxt
    by_cases hxi : x = i
    · subst x
      rw [gi] at hxg
      exact gu ▸ hc u hxg
    · simpa [g, change_ne hxu, change_ne hxi] using hxg
  have inside (x : V) (hx : x ≠ u) : x ∈ T :=
    (mem_erase.mp (root_closed_iff.mp ((root_erase_iff hf _).mpr hx) _ ht' stable)).2
  by_cases hy : y = u
  · subst y
    exact gi ▸ hc i (inside i hi)
  · exact inside y hy

/-- Row sums determine the probabilities once the support has been identified. -/
theorem twins_of_branches (hp : Law P) (hi : i ≠ u) (hne : f i ≠ i) (hu : f i ≠ u)
    (hs : f u = f (f i)) (hb : ∀ x y, 0 < P x y → y = f x ∨ (x = i ∧ y = u)) :
    P i u + P i (f i) = 1 ∧ P = twins (change (change f i u) u (f i)) i (P i (f i)) := by
  have zeros (x y : V) (hy : y ≠ f x) (he : x = i → y ≠ u) : P x y = 0 := by
    apply le_antisymm _ (hp.1 _ _)
    exact le_of_not_gt fun h => (hb x y h).elim hy fun a => he a.1 a.2
  have total : P i u + P i (f i) = 1 := by
    have he := add_sum_erase univ (P i) (mem_univ u)
    rw [sum_eq_single_of_mem (f i) (mem_erase.mpr ⟨hu, mem_univ _⟩) (fun y hy h =>
      zeros i y h fun _ => (mem_erase.mp hy).1), hp.2] at he
    exact he
  let g := change (change f i u) u (f i)
  have gi : g i = u := by simp [g, change_ne hi]
  have gu : g u = f i := change_self _ _ _
  have gfi : g (f i) = f (f i) := by simp [g, change_ne hu, change_ne hne]
  have ha : change g u (f (f i)) = change f i u := by
    funext x
    by_cases hx : x = u
    · subst x
      simp [change_ne hi.symm, hs]
    · simp only [g, change_ne hx]
  have hbb : change (change f i u) i (f i) = f := by
    funext x
    by_cases hx : x = i
    · simp [hx]
    · simp [change_ne hx]
  refine ⟨total, ?_⟩
  funext x y
  change P x y = twins g i (P i (f i)) x y
  simp only [twins, gi, gu, gfi, ha, hbb]
  by_cases hxi : x = i
  · subst x
    rw [change_self]
    by_cases hyu : y = u
    · subst y
      simp [hu]
      linarith
    by_cases hyi : y = f i
    · subst y
      simp [hu.symm]
    · simp [Ne.symm hyu, Ne.symm hyi, zeros i y hyi fun _ => hyu]
  · rw [change_ne hxi]
    by_cases hy : y = f x
    · subst y
      have he := hp.2 x
      rw [sum_eq_single_of_mem (f x) (mem_univ _) (fun y _ h =>
        zeros x y h fun e => (hxi e).elim)] at he
      simp [he]
    · simp [Ne.symm hy, zeros x y hy fun e => (hxi e).elim]

theorem endpoint_iff (hn : 3 ≤ Fintype.card V) :
    (Law P ∧ Irreducible P ∧ excess P = 1 ∧ supported P = ∅) ↔
      ∃ f i p, Tour f ∧ 0 < p ∧ p < 1 ∧ P = twins f i p := by
  constructor
  · rintro ⟨hp, hir, hx, he⟩
    have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hs := endpoint_saturation hp (hir.oneMass_pos hp) hx he
    obtain ⟨r⟩ := hv
    obtain ⟨f, hw, hr⟩ := positive_tree hp hir r
    obtain ⟨u, hf⟩ := hs f hw ⟨r, hr⟩
    obtain ⟨i, hi, hin, hsucc, hb⟩ := hs.branches hn hp hir hf hw
    have hne : f i ≠ i := fun e => hs.no_loop hn hp hir i (by simpa [e] using hw i)
    have hu := missing_avoided hf ⟨r, hr⟩ i
    obtain ⟨ht, hP⟩ := twins_of_branches hp hi hne hu hsucc hb
    exact ⟨_, i, P i (f i), splice_tour hf hi, hw i, by linarith, hP⟩
  · rintro ⟨f, i, p, hf, hp, h1, rfl⟩
    obtain ⟨hl, hir, hx, hno, _⟩ := twins_endpoint hf i hn hp h1
    refine ⟨hl, hir, hx, eq_empty_iff_forall_notMem.mpr fun g hg => ?_⟩
    obtain ⟨x, hz⟩ := hno g (mem_supported.mp hg).1
    exact (step_pos hl hg x).ne' hz

end Kemeny
