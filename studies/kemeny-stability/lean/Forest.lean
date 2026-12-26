import Base
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A row expansion for rooted forests

A root replaces its row by a unit row. Under a deterministic choice of
successors one can promote a vertex pointing to a root to a new root by
adding the latter's row. This preserves both the determinant and the
condition that every closed set meets the roots.
-/

namespace Kemeny
open Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The row Laplacian with boundary values prescribed at the vertices in `S`. -/
noncomputable def cut (P : V → V → ℝ) (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    if i ∈ S then (1 : Matrix V V ℝ) i j else (1 : Matrix V V ℝ) i j - P i j

/-- Transition array of a deterministic successor map. -/
noncomputable def jump (f : V → V) (i j : V) : ℝ := (1 : Matrix V V ℝ) (f i) j

omit [Fintype V] in
theorem hits_promote {f : V → V} {S : Finset V} {i : V} (hi : f i ∈ S) :
    Hits f (insert i S) ↔ Hits f S := by
  constructor
  · intro h T hn hc
    obtain ⟨r, hr, hmem⟩ := h T hn hc
    rcases mem_insert.mp hmem with rfl | hS
    · exact ⟨f r, hc r hr, hi⟩
    · exact ⟨r, hr, hS⟩
  · intro h T hn hc
    obtain ⟨r, hr, hmem⟩ := h T hn hc
    exact ⟨r, hr, mem_insert_of_mem hmem⟩

theorem det_promote {f : V → V} {S : Finset V} {i : V} (hi : i ∉ S) (hf : f i ∈ S) :
    (cut (jump f) (insert i S)).det = (cut (jump f) S).det := by
  have hne : i ≠ f i := fun e => hi (e.symm ▸ hf)
  let A := cut (jump f) S
  have h : cut (jump f) (insert i S) = A.updateRow i (A i + A (f i)) := by
    ext k j
    by_cases hk : k = i
    · subst k
      rw [updateRow_self]
      simp [A, cut, jump, hi, hf]
    · rw [updateRow_ne hk]
      simp [A, cut, hk]
  rw [h, det_updateRow_add_self A hne]

/-- When no edge enters the boundary, the columns indexed by its complement sum to zero. -/
theorem det_closed_complement {f : V → V} {S : Finset V}
    (hc : ∀ i ∉ S, f i ∉ S) {j : V} (hj : j ∉ S) :
    (cut (jump f) S).det = 0 := by
  let c : V → ℝ := fun k => if k ∈ S then 0 else 1
  let A := cut (jump f) S
  have h : (A.updateCol j (fun i => ∑ k, c k • A i k)).det = 0 := by
    apply det_eq_zero_of_column_eq_zero j
    intro i
    rw [updateCol_self]
    by_cases hi : i ∈ S
    · simp [A, cut, hi, Matrix.one_apply]
      simp [c, hi]
    · simp [A, cut, jump, hi, Matrix.one_apply, mul_sub, sum_sub_distrib]
      simp [c, hi, hc i hi]
  rw [det_updateCol_sum] at h
  simpa [c, hj] using h

theorem det_jump (f : V → V) (S : Finset V) :
    (cut (jump f) S).det = if Hits f S then 1 else 0 := by
  refine S.strongDownwardInductionOn (n := Fintype.card V) ?_ (card_le_univ S)
  intro T ih _
  by_cases h : ∃ i ∉ T, f i ∈ T
  · obtain ⟨i, hi, hf⟩ := h
    rw [← det_promote hi hf, ih (card_le_univ _) (ssubset_insert hi), hits_promote hf]
  push Not at h
  by_cases ht : ∀ i, i ∈ T
  · have hh : Hits f T := by
      intro U hn _
      obtain ⟨i, hi⟩ := hn
      exact ⟨i, hi, ht i⟩
    have he : cut (jump f) T = 1 := by ext i j; simp [cut, ht]
    rw [he, det_one, ite_eq_left hh]
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  have hh : ¬Hits f T := by
    intro hall
    obtain ⟨r, hr, hr'⟩ := hall Tᶜ ⟨i, mem_compl.mpr hi⟩
      (fun j hj => mem_compl.mpr (h j (mem_compl.mp hj)))
    exact mem_compl.mp hr hr'
  rw [ite_eq_right hh, det_closed_complement h hi]

theorem cut_det {P : V → V → ℝ} (h : Law P) (S : Finset V) :
    (cut P S).det = ∑ f : V → V, if Hits f S then wt P f else 0 := by
  let row := fun (i k j : V) =>
    if i ∈ S then (1 : Matrix V V ℝ) i j
    else (1 : Matrix V V ℝ) i j - (1 : Matrix V V ℝ) k j
  let D := (Matrix.detRowAlternating (n := V) (R := ℝ)).toMultilinearMap
  have e : cut P S = Matrix.of fun i => ∑ k, P i k • row i k := by
    ext i j
    by_cases hi : i ∈ S
    · simp [cut, row, hi, ← Finset.sum_mul, h.2 i]
    · simp [cut, row, hi, mul_sub, sum_sub_distrib, h.2 i, Matrix.one_apply]
  rw [e]
  change D (fun i => ∑ k, P i k • row i k) = _
  rw [D.map_sum (fun (i k : V) => P i k • row i k)]
  refine Finset.sum_congr rfl ?_
  intro f _
  rw [D.map_smul_univ (fun i => P i (f i)) (fun i => row i (f i))]
  change wt P f * (cut (jump f) S).det = _
  rw [det_jump]
  split <;> simp

end Kemeny
