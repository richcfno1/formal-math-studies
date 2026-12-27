import Orders
import Frontier

/-! Characterizing the masks that preserve the order on positive support. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Classical

variable {M : V → V → Prop} {w : K}

noncomputable def binary (p q : Equiv.Perm V) := left p q p

theorem binary_only (p q : Equiv.Perm V) {i j : V}
    (m : Moves (binary p q i) (binary q p i) j) :
    p i ≠ q i ∧ (j = p i ∨ j = q i) := by
  constructor
  · intro eq
    simp [Moves,binary,left,eq] at m
  by_contra! e
  apply m
  intro k
  simp only [binary,left,score,e.1,e.2,↓reduceIte]
  split_ifs <;> omega

theorem binary_poles (p q : Equiv.Perm V) :
    Stable (binary p q) (binary q.symm p.symm) p ∧
    Stable (binary p q) (binary q.symm p.symm) q := poles p q p q.symm

theorem synchrony_iff (hw : 0 < w) :
    Forest M ↔ ∀ A B C D X, Fits M A B C D → Fair A B X (w+w) → Fair C D X (w+w) →
      Coherent (select A C) X := by
  constructor
  · intro f A B C D X h hx hy
    obtain ⟨hr,hg,hf⟩ := two h f hx hy
    exact support_order hr hf hg
  intro all p q h
  have f : Fits M (binary p q) (binary q.symm p.symm) (binary q p) (binary p.symm q.symm) := by
    refine ⟨strict_left _ _ _,strict_left _ _ _, strict_left _ _ _,strict_left _ _ _,?_⟩
    intro i j m
    obtain ⟨ne,e|e⟩ := binary_only p q m.1
    · exact e ▸ (h i ne).1
    exact e ▸ (h i ne).2
  have first := mixture f.1 f.2.1 (binary_poles p q).1 (binary_poles p q).2 hw.le
  have last := mixture f.2.2.1 f.2.2.2.1 (binary_poles q p).1 (binary_poles q p).2 hw.le
  have eq : pair q p w = pair p q w := by funext i j; simp [pair,add_comm]
  rw [eq] at last
  have hc := all _ _ _ _ _ f first last
  ext i
  by_contra ne
  have h₁ : 0 < pair p q w i (p i) := by simp [pair,atom,Ne.symm ne,hw]
  have h₂ : 0 < pair p q w i (q i) := by simp [pair,atom,ne,hw]
  have hh := hc false true i (p i) (q i) h₁ h₂
  simp [select,binary,left,score,ne,Ne.symm ne] at hh

-- Sparsity certificates use all agreeing edges outside the mask freely.
omit [Fintype V] in
theorem trim_row {i : V} (single : ∀ j k, M i j → M i k → j = k)
    (rest : Forest (fun r c => r ≠ i ∧ M r c)) : Forest M := by
  intro p q h
  apply rest p q
  intro r e
  have ne : r ≠ i := by
    intro eq
    subst r
    exact e (single _ _ (h i e).1 (h i e).2)
  exact ⟨⟨ne,(h r e).1⟩,⟨ne,(h r e).2⟩⟩

omit [Fintype V] in
theorem flip_forest (h : Forest M) : Forest (fun i j => M j i) := by
  intro p q e
  have eq := h p.symm q.symm (by
    intro i ne
    have a : p (p.symm i) ≠ q (p.symm i) := by
      rw [p.apply_symm_apply]
      exact fun g => ne ((Equiv.eq_symm_apply q).mpr g.symm)
    have b : p (q.symm i) ≠ q (q.symm i) := by
      rw [q.apply_symm_apply]
      exact fun g => ne ((Equiv.symm_apply_eq p).mpr g.symm)
    exact ⟨by simpa using (e _ a).1, by simpa using (e _ b).2⟩)
  exact congrArg Equiv.symm eq

end Marriage
