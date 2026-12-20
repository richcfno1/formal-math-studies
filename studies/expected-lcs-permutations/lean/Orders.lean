import Quadratics
import Subsequences

namespace Permutations

abbrev N := 2048383

theorem size_symbols : Fintype.card Quad = N := by
  simp [Quad, F, Fintype.card_prod, ZMod.card, N]

noncomputable def label : Quad ≃ Fin N := Fintype.equivFinOfCardEq size_symbols

theorem sorted_order (z : Seed) :
    ∃ π : Perm N, StrictMono ((key z ∘ label.symm) ∘ π) :=
  exists_sorted _ ((key_inj z).comp label.symm.injective)

noncomputable def word (z : Seed) : Perm N := (sorted_order z).choose

theorem increasing (z : Seed) : StrictMono ((key z ∘ label.symm) ∘ word z) :=
  (sorted_order z).choose_spec

/-- Convert a common subsequence of two permutations back to quadratic symbols. -/
theorem symbols {z w : Seed} {m : ℕ} (h : Common (word z) (word w) m) :
    ∃ x : Fin m → Quad, StrictMono (key z ∘ x) ∧ StrictMono (key w ∘ x) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  refine ⟨(label.symm ∘ word z) ∘ f,(increasing z).comp hf,?_⟩
  intro i j hij
  simp only [Function.comp_apply, he]
  exact increasing w (hg hij)

/-- To count a chain, it suffices to separate its comparable elements. -/
theorem count_by {z w : Seed} {A : Type} [Fintype A] (code : Quad → A)
    (sep : ∀ x y, key z x ≤ key z y → key w x ≤ key w y → code x = code y → x = y) :
    lcs (word z) (word w) ≤ Fintype.card A := by
  refine lcs_le.mpr fun m h => ?_
  obtain ⟨x,hz,hw⟩ := symbols h
  have one {i j : Fin m} (le : i ≤ j) (eq : (code ∘ x) i = (code ∘ x) j) : i = j := by
    have e := sep (x i) (x j) (hz.monotone le) (hw.monotone le) eq
    exact hz.injective (congrArg (key z) e)
  have inj : Function.Injective (code ∘ x) := by
    intro i j eq
    rcases le_total i j with h|h
    · exact one h eq
    · exact (one h eq.symm).symm
  simpa using Fintype.card_le_of_injective _ inj

def distinctCode (z w : Seed) (x : Quad) : Fin 256 × Fin 2 :=
  (⟨ord z.2.1 (value z.1 x) + ord w.2.1 (value w.1 x), by
    have h := ord_lt z.2.1 (value z.1 x)
    have g := ord_lt w.2.1 (value w.1 x)
    omega⟩, ⟨((slope z.1 x).val + (slope w.1 x).val)/127, by
    have h := ZMod.val_lt (slope z.1 x)
    have g := ZMod.val_lt (slope w.1 x)
    omega⟩)

theorem distinct_sites (z w : Seed) (d : z.1 ≠ w.1) :
    lcs (word z) (word w) ≤ 512 := by
  suffices lcs (word z) (word w) ≤ Fintype.card (Fin 256 × Fin 2) by
    simpa [Fintype.card_prod] using this
  apply count_by (distinctCode z w)
  intro x y hz hw eq
  have hm := congrArg (fun a => a.1.val) eq
  have hc := congrArg (fun a => a.2.val) eq
  simp only [distinctCode] at hm hc
  have hs := first_le hz
  have ht := first_le hw
  have es : value z.1 x = value z.1 y := ord_inj (u := z.2.1) (by omega)
  have et : value w.1 x = value w.1 y := ord_inj (u := w.2.1) (by omega)
  exact two_sites d es et (second_le hz es) (second_le hw et) hc

def sameCode (t : F) (u v a b : Mask) (x : Quad) :
    Fin (capacity u a) × F × Fin (capacity v b) :=
  (⟨pack u a (binary (value t x)),pack_lt ..⟩,slope t x,⟨pack v b (binary x.1),pack_lt ..⟩)

theorem same_site (t : F) (u v a b : Mask) :
    lcs (word (t,u,v)) (word (t,a,b)) ≤ capacity u a * (127 * capacity v b) := by
  suffices lcs (word (t,u,v)) (word (t,a,b)) ≤
      Fintype.card (Fin (capacity u a) × F × Fin (capacity v b)) by
    simpa [Fintype.card_prod,F,ZMod.card] using this
  apply count_by (sameCode t u v a b)
  intro x y hz hw eq
  have hm := congrArg (fun a => a.1.val) eq
  have hd := congrArg (fun a => a.2.1) eq
  have hc := congrArg (fun a => a.2.2.val) eq
  simp only [sameCode] at hm hd hc
  have es : value t x = value t y := binary_inj (pair_inj (u := u) (v := a)
    (first_le (z := (t,u,v)) hz) (first_le (z := (t,a,b)) hw) hm)
  have ea : x.1 = y.1 := binary_inj (pair_inj (u := v) (v := b)
    (third_le (z := (t,u,v)) hz es hd) (third_le (z := (t,a,b)) hw es hd) hc)
  exact reconstruct es hd ea

end Permutations
