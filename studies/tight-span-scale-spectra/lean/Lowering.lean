import Geometry

namespace SpanScale
open Finset
variable {X Y : Type} [Fintype X] {D : MatrixOn X} {U : MatrixOn Y}

theorem lower_one (hd : Law D) (i : X) {f : X → ℝ} (hf : Dominates D f) :
    ∃ g : X → ℝ, g ≤ f ∧ Dominates D g ∧ (∀ j, j ≠ i → g j = f j) ∧
      ∃ j, D i j = g i + g j := by
  classical
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun j => D i j - f j) ⟨i,mem_univ _⟩
  let g := Function.update f i (max 0 (D i a - f a))
  have hi : g i = max 0 (D i a - f a) := Function.update_self _ _ _
  have he : ∀ j, j ≠ i → g j = f j := fun j h => Function.update_of_ne h _ _
  have ht (j : X) : D i j ≤ g i + g j := by
    by_cases h : j = i
    · subst j
      rw [hd.diag]
      exact add_nonneg (hi.symm ▸ le_max_left _ _) (hi.symm ▸ le_max_left _ _)
    have hl := ha j (mem_univ _)
    rw [hi,he j h]
    exact sub_le_iff_le_add.mp (le_trans hl (le_max_right _ _))
  refine ⟨g,?_,?_,he,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rw [hi]
      exact max_le (nonnegative hd hf _) (sub_le_iff_le_add.mpr (hf _ _))
    exact (he j h).le
  · intro j k
    by_cases hj : j = i
    · subst j
      exact ht k
    by_cases hk : k = i
    · subst k
      rw [hd.symm,add_comm]
      exact ht j
    rw [he j hj,he k hk]
    exact hf _ _
  · by_cases h : D i a - f a ≤ 0
    · exact ⟨i, by rw [hd.diag,hi,max_eq_left h,zero_add]⟩
    have hn : a ≠ i := by
      rintro rfl
      rw [hd.diag] at h
      exact h (sub_nonpos.mpr (nonnegative hd hf _))
    exact ⟨a,by rw [hi,max_eq_right (le_of_not_ge h),he _ hn,sub_add_cancel]⟩

/-- Lower every row at the same column, preserving the directed upper bounds. -/
theorem sweep (hd : Law D) (hu : Law U) (s : Finset X) {F : Y → X → ℝ}
    (hf : ∀ a, Dominates D (F a)) (hb : Bounded U F) :
    ∃ G : Y → X → ℝ, G ≤ F ∧ (∀ a, Dominates D (G a)) ∧ Bounded U G ∧
      ∀ i ∈ s, ∀ a, ∃ j, D i j = G a i + G a j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,le_rfl,hf,hb,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨G,hg,hm,hn,ht⟩ := ih
    choose H hh hk he hp using fun a => lower_one hd i (hm a)
    refine ⟨H,fun a j => (hh a j).trans (hg a j),hk,?_,?_⟩
    · intro a b x
      by_cases h : x = i
      · subst x
        obtain ⟨j,hj⟩ := hp a
        by_cases e : j = i
        · subst j
          rw [hd.diag] at hj
          linarith [positive hu a b,nonnegative hd (hk b) i]
        have ha := hn b a j
        rw [hu.symm b a,← he a j e,← he b j e] at ha
        linarith [hk b i j]
      rw [he a x h,he b x h]
      exact hn a b x
    · intro j hj a
      rcases mem_insert.mp hj with rfl|hj
      · exact hp a
      obtain ⟨k,heq⟩ := ht j hj a
      exact ⟨k,le_antisymm (hk a j k) ((add_le_add (hh a j) (hh a k)).trans heq.ge)⟩

theorem tighten (hd : Law D) (hu : Law U) {F : Y → X → ℝ}
    (hf : ∀ a, Dominates D (F a)) (hb : Bounded U F) :
    ∃ G : Y → X → ℝ, G ≤ F ∧ (∀ a, Tight D (G a)) ∧ Bounded U G := by
  obtain ⟨G,hg,hm,hn,ht⟩ := sweep hd hu univ hf hb
  exact ⟨G,hg,fun a => ⟨hm a,fun i => ht i (mem_univ _) a⟩,hn⟩

end SpanScale
