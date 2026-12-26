import Forest
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The forest polynomial

Expand the characteristic polynomial of the transition matrix minus the
identity, with one factor of `X` per selected root. The two lowest nonconstant
coefficients count single roots and unordered pairs of roots, respectively.
-/

namespace Kemeny
open Finset Matrix Polynomial
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The determinant of `X I + I − P`, with no irreducibility requirement. -/
noncomputable def forestPoly (P : V → V → ℝ) : ℝ[X] :=
  (Matrix.of P - 1).charpoly

theorem forest_expansion (P : V → V → ℝ) :
    forestPoly P = ∑ S : Finset V, C (cut P S).det * X ^ S.card := by
  let D := (Matrix.detRowAlternating (n := V) (R := ℝ[X])).toMultilinearMap
  let A : V → V → ℝ[X] := fun i => (X : ℝ[X]) • (1 : Matrix V V ℝ[X]) i
  let B : V → V → ℝ[X] := fun i j => C ((1 : Matrix V V ℝ) i j - P i j)
  have h : forestPoly P = D (A + B) := by
    have e : charmatrix (Matrix.of P - 1) = Matrix.of (A + B) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [hij, A, B, charmatrix, Matrix.one_apply]
      ring
    unfold forestPoly charpoly
    rw [e]
    rfl
  rw [h, D.map_add_univ]
  refine Finset.sum_congr rfl ?_
  intro S _
  let M := (C : ℝ →+* ℝ[X]).mapMatrix (cut P S)
  have e : S.piecewise A B = S.piecewise (fun i => (X : ℝ[X]) • M i) M := by
    funext i j
    by_cases hi : i ∈ S
    · simp [Finset.piecewise, hi, A, M, cut, Matrix.one_apply]
    · simp [Finset.piecewise, hi, B, M, cut]
  rw [e, D.map_piecewise_smul (fun _ => X) M S, RingHom.map_det, mul_comm]
  simp [D, Matrix.det, M]

theorem forest_coeff (P : V → V → ℝ) (k : ℕ) :
    (forestPoly P).coeff k = ∑ S : Finset V, if S.card = k then (cut P S).det else 0 := by
  rw [forest_expansion, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow, eq_comm (a := k)]

theorem forest_one (P : V → V → ℝ) :
    (forestPoly P).coeff 1 = ∑ i, (cut P {i}).det := by
  rw [forest_coeff, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => ({i} : Finset V)) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp
  · simp
  · intro S hS
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (mem_filter.mp hS).2
    exact ⟨i, mem_univ i, hi.symm⟩

theorem pairs_pointed (P : V → V → ℝ) (i : V) :
    (∑ j, if i ≠ j then (cut P {i,j}).det else 0) =
      ∑ S : Finset V, if S.card = 2 ∧ i ∈ S then (cut P S).det else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => ({i,j} : Finset V)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp [(mem_filter.mp hj).2]
  · intro j hj k _ he
    have h : j ∈ ({i,k} : Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self j)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left (Ne.symm (mem_filter.mp hj).2))
  · intro S hS
    obtain ⟨hcard, hmem⟩ := (mem_filter.mp hS).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases mem_insert.mp hmem with rfl | hi
    · exact ⟨b, by simp [hab], rfl⟩
    · have := mem_singleton.mp hi
      subst b
      exact ⟨a, by simp [hab.symm], pair_comm _ _⟩

theorem forest_two (P : V → V → ℝ) :
    2 * (forestPoly P).coeff 2 = ∑ i, ∑ j, if i ≠ j then (cut P {i,j}).det else 0 := by
  simp_rw [pairs_pointed]
  rw [forest_coeff, mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases h : S.card = 2
  · simp [h]
  · simp [h]

end Kemeny
