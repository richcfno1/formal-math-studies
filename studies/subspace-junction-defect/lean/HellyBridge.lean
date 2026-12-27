import Sharp


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


variable {ι : Type*}

def Shared (B C : Submodule K V) (P : ι → Shape) (s : Finset ι) (t : ℤ) : Prop :=
  ∃ U, Assigned B C P U ∧ t ≤ rk (⨅ i ∈ s, U i)

theorem shared_iff (P : ι → Shape) (h : ∀ i, Fits B C (P i))
    (s : Finset ι) (t : ℤ) : Shared B C P s t ↔ Feasible (frame B C) P s t := by
  classical
  constructor
  · rintro ⟨U, g, ht⟩
    let X := ⨅ i ∈ s, U i
    refine ⟨profile B C X, (profile_fits _ _ _).1, (profile_fits _ _ _).2,
      by rw [profile_size]; exact ht, ?_⟩
    intro i hi
    rw [← g i]
    exact profile_mono _ _ (iInf₂_le i hi)
  · rintro ⟨p, hg, hf, ht, hl⟩
    obtain ⟨S, he⟩ := realized_iff.mpr (show Fits B C p from ⟨hg, hf⟩)
    have lift (i : ι) : ∃ U, profile B C U = P i ∧ (i ∈ s → S ≤ U) := by
      by_cases hi : i ∈ s
      · obtain ⟨T, hh, e⟩ := extend (A := S) (h i) (by rw [he]; exact hl i hi)
        exact ⟨T, e, fun _ => hh⟩
      obtain ⟨T, e⟩ := realized_iff.mpr (h i)
      exact ⟨T, e, fun hm => (hi hm).elim⟩
    choose U hu hs using lift
    refine ⟨U, hu, ht.trans ?_⟩
    rw [← he, profile_size]
    exact rk_mono (le_iInf₂ hs)

theorem sharp_threshold (P : ι → Shape) (a : ι) (h : ∀ i, Fits B C (P i))
    (ha : profile B C A = P a) {t : ℤ} (ht : t ≤ size (frame B C)) :
    (∃ U, U a = A ∧ Assigned B C P U ∧ t ≤ rk (⨅ i, U i)) ↔
    ∀ s : Finset ι, s.card ≤ hellyNumber (frame B C) t → Shared B C P s t := by
  rw [intersection_test P a h ha, ← common_iff_cuts P a (fun i => (h i).1)]
  constructor
  · rintro ⟨p, hp, hs, hl⟩ s _
    exact (shared_iff P h s t).mpr
      ⟨p, hp, below_trans (hl a) (h a).2, hs, fun i _ => hl i⟩
  · intro hg
    by_contra hn
    obtain ⟨s, hs, he⟩ := small_obstruction P a h ht hn
    exact he ((shared_iff P h s t).mp (hg s hs))

theorem threshold_witness (B C : Submodule K V) {t : ℤ}
    (ht : 1 ≤ t) (hu : t ≤ size (frame B C)) :
    ∃ (s : Finset (Fin 4)) (P : Fin 4 → Shape),
      s.card = hellyNumber (frame B C) t ∧ (∀ i, Fits B C (P i) ∧ (P i).d = 0) ∧
      ¬ Shared B C P s t ∧ ∀ u, u ⊂ s → Shared B C P u t := by
  obtain ⟨s, P, he, hh, hn, hg⟩ := sharp_helly B C ht hu
  have eqv := shared_iff P (fun i => (hh i).1)
  exact ⟨s, P, he, hh, mt (eqv s t).mp hn, fun u h => (eqv u t).mpr (hg u h)⟩

end Junction
