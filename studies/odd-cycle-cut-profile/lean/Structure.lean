import Patterns

/-!
# A weighted five-cycle homomorphism theorem

In a maximal support the common neighborhood at every nonedge is
larger than the exceptional set of the frame. Hence labeled vertices
have exactly the same neighbors as their representatives.
-/

namespace OddCut

open Finset

variable {V : Type} [Fintype V] {w : V → ℝ} {R : V → V → Prop} {d : ℝ}
    {c : I → V} {x y : V} {i : I}

theorem outside_sparse (hw : Prob w) (hf : Free R) (hs : Saturated R)
    (hd : MinDeg w R d) (hc : Frame R c) (ht : 3 < 8*d)
    (hne : x ≠ y) (hxy : ¬R x y) :
    ∃ z k, R x z ∧ R y z ∧ Label R c z k := by
  by_contra! h
  have hsub : ∀ z, (R x z ∧ R y z) → Sparse R c z := by
    rintro z ⟨hx, hy⟩ ⟨k,hk⟩
    exact h z k hx hy hk
  have hm := (common_mass hw hf hs hd hne hxy).trans ((mass_mono hw hsub).trans
    (sparse_mass hw hf hc hd))
  linarith

theorem frame_subset (hw : Prob w) (hf : Free R) (hs : Saturated R)
    (hd : MinDeg w R d) (hc : Frame R c) (ht : 3 < 8*d)
    (hx : Label R c x i) (he : R (c i) y) : R x y := by
  have hne : x ≠ y := by
    intro e
    subst y
    have h := label_far hf (hc i) hx he
    exact no_common _ _ _ h h h
  by_contra hn
  obtain ⟨z,k,hxz,hyz,hz⟩ := outside_sparse hw hf hs hd hc ht hne hn
  have he' := hz i ((near_rev i k).mp (label_far hf hx hz hxz))
  exact hf.2 _ _ _ he hyz (hf.1 _ _ he')

theorem frame_twin (hw : Prob w) (hf : Free R) (hs : Saturated R)
    (hd : MinDeg w R d) (hc : Frame R c) (ht : 3 < 8*d)
    (hx : Label R c x i) : R x y ↔ R (c i) y := by
  refine ⟨fun he => ?_, frame_subset hw hf hs hd hc ht hx⟩
  have hne : c i ≠ y := by
    intro e
    subst y
    have h := label_far hf hx (hc i) he
    exact no_common _ _ _ h h h
  by_contra hn
  obtain ⟨z,k,hiz,hyz,hz⟩ := outside_sparse hw hf hs hd hc ht hne hn
  have hnear := label_far hf (hc i) hz hiz
  have hxz := frame_subset hw hf hs hd hc ht hz (hf.1 _ _ (hx k hnear))
  exact hf.2 _ _ _ he hyz (hf.1 _ _ hxz)

/-- A label class misses both neighborhoods on the opposite edge. -/
theorem label_cap (hw : Prob w) (hf : Free R) (hd : MinDeg w R d) (hc : Frame R c)
    (i : I) : mass w (fun y => Label R c y i) ≤ 1 - 2*d := by
  let a := c (nx (nx i))
  let b := c (pv (pv i))
  have hab : R a b := hc _ _ (opposite_edge _)
  have h (y : V) : bit (Label R c y i) + bit (R a y) + bit (R b y) ≤ 1 := by
    by_cases hy : Label R c y i
    · have ha : ¬R a y := fun he => hf.2 y (c (nx i)) a (hy _ (near_next i))
        (hc _ _ (near_next _)) (hf.1 _ _ he)
      have hb : ¬R b y := fun he => hf.2 y (c (pv i)) b (hy _ (near_prev i))
        (hc _ _ (near_prev _)) (hf.1 _ _ he)
      simp [bit, hy, ha, hb]
    · by_cases ha : R a y
      · have hb : ¬R b y := fun he => hf.2 _ _ _ hab he ha
        simp [bit, hy, ha, hb]
      · simpa [bit_false hy, bit_false ha] using bit_le (R b y)
  have ht := avg_le hw h
  simp only [avg_add] at ht
  have ha := hd a
  have hb := hd b
  unfold mass at *
  linarith

theorem all_labeled (hw : Prob w) (hf : Free R) (hs : Saturated R)
    (hd : MinDeg w R d) (hc : Frame R c) (ht : 3 < 8*d) (x : V) :
    ∃ i, Label R c x i := by
  by_contra h
  have choice : ∃ i, ∀ k, R x (c k) → k = i := by
    by_cases he : ∃ i, R x (c i)
    · obtain ⟨i,hi⟩ := he
      exact ⟨i, fun k hk => sparse_unique hf hc h hk hi⟩
    · exact ⟨0, fun k hk => (he ⟨k,hk⟩).elim⟩
  obtain ⟨i,hi⟩ := choice
  have hsub (y : V) : bit (R x y) ≤ bit (Sparse R c y) + bit (Label R c y i) := by
    by_cases he : R x y
    · rw [bit_true he]
      by_cases hy : Sparse R c y
      · rw [bit_true hy]
        exact le_add_of_nonneg_right (bit_nonneg _)
      obtain ⟨k,hk⟩ := not_not.mp hy
      have hxk := (frame_twin hw hf hs hd hc ht hk).mp (hf.1 _ _ he)
      have hki := hi k (hf.1 _ _ hxk)
      rw [bit_true (show Label R c y i from hki ▸ hk)]
      exact le_add_of_nonneg_left (bit_nonneg _)
    · rw [bit_false he]
      exact add_nonneg (bit_nonneg _) (bit_nonneg _)
  have hm := avg_mono hw hsub
  rw [avg_add] at hm
  have h1 := sparse_mass hw hf hc hd
  have h2 := label_cap hw hf hd hc i
  have h3 := hd x
  unfold mass at *
  linarith

theorem five_coloring (hw : Prob w) (hf : Free R) (hb : ¬ Bip R)
    (hd : MinDeg w R d) (ht : 3 < 8*d) :
    ∃ a : V → I, Function.Surjective a ∧ ∀ x y, R x y → Near (a x) (a y) := by
  obtain ⟨S,hs,he,hm⟩ := complete_support hf
  have hb' : ¬ Bip S := fun ⟨b,hb'⟩ => hb ⟨b,fun x y h => hb' x y (he _ _ h)⟩
  have hd' : MinDeg w S d := fun x => (hd x).trans (mass_mono hw (he x))
  obtain ⟨c,hc⟩ := saturated_frame hs hb' hm
  choose a ha using all_labeled hw hs hm hd' hc ht
  refine ⟨a,fun i => ⟨c i, ?_⟩,fun x y h => label_far hs (ha x) (ha y) (he x y h)⟩
  symm
  apply near_unique
  · exact (frame_antichord hs hc).mp (ha (c i) _ (near_next _))
  · exact (frame_antichord hs hc).mp (ha (c i) _ (near_prev _))

end OddCut
