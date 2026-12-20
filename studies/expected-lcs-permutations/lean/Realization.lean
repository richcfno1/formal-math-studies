import Products

namespace Permutations

theorem rated_restrict {n m k : ℕ} (h : Rated n m) {U : Type} [Fintype U]
    (hu : Fintype.card U = k) (le : k ≤ n) :
    ∃ (B : Type) (_ : Fintype B), Nonempty B ∧
    ∃ (r : B → U → ℕ) (c : B → B → ℕ),
      (∀ b, Function.Injective (r b)) ∧ (∀ b x, r b x < k) ∧
      (∀ b d, Coded (r b) (r d) (c b d)) ∧
      ∀ b, ∑ d, c b d ≤ m * Fintype.card B := by
  obtain ⟨A,B,ia,ib,hb,ha,r,c,ri,rc,rw⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card A by rw [hu,ha]; exact le)
  let u := Fintype.equivFinOfCardEq hu
  let K (z : B) := r z ∘ e ∘ u.symm
  have hk (z : B) : Function.Injective (K z) := (ri z).comp (e.injective.comp u.symm.injective)
  choose π mono using fun z => exists_sorted (K z) (hk z)
  let q (z : B) (x : U) := ((π z).symm (u x)).val
  have lift (z : B) (x y : U) (le : q z x ≤ q z y) : r z (e x) ≤ r z (e y) := by
    have h' := (mono z).monotone (a := (π z).symm (u x)) (b := (π z).symm (u y)) le
    simpa [K] using h'
  refine ⟨B,ib,hb,q,c,?_,fun _ _ => Fin.isLt _,?_,rw⟩
  · exact fun z _ _ h' => u.injective ((π z).symm.injective (Fin.ext h'))
  · intro z w
    obtain ⟨f,hf⟩ := rc z w
    exact ⟨f ∘ e,fun x y hz hw eq => e.injective (hf _ _ (lift z x y hz)
      (lift w x y hw) eq)⟩

theorem coded_length {n m : ℕ} {r s : Fin n → ℕ} {π τ : Perm n}
    (h : Coded r s m) (hr : StrictMono (r ∘ π)) (hs : StrictMono (s ∘ τ)) :
    lcs π τ ≤ m := by
  obtain ⟨c,hc⟩ := h
  refine lcs_le.mpr fun l hh => ?_
  obtain ⟨f,g,hf,hg,he⟩ := hh
  have one {i j : Fin l} (le : i ≤ j) (eq : (c ∘ π ∘ f) i = (c ∘ π ∘ f) j) : i = j := by
    have hw : s (π (f i)) ≤ s (π (f j)) := by
      rw [he,he]
      exact hs.monotone (hg.monotone le)
    exact hf.injective (π.injective (hc _ _ (hr.monotone (hf.monotone le)) hw eq))
  have inj : Function.Injective (c ∘ π ∘ f) := by
    intro i j eq
    rcases le_total i j with h|h
    · exact one h eq
    · exact (one h eq.symm).symm
  simpa using Fintype.card_le_of_injective _ inj

theorem realize {n m k : ℕ} (h : Rated n m) (le : k ≤ n) :
    ∃ p : Perm k → ℝ, Probability p ∧ expected p ≤ m := by
  obtain ⟨B,ib,hb,r,c,ri,_,rc,rw⟩ := rated_restrict h (Fintype.card_fin k) le
  choose π mono using fun z => exists_sorted (r z) (ri z)
  refine ⟨law π,normalized π,by_rows π (b := m) ?_⟩
  intro z
  exact (Finset.sum_le_sum fun w _ => coded_length (rc z w) (mono z) (mono w)).trans (rw z)

end Permutations
