import ForestTrace
import Domain
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The first-step characterization

On an irreducible finite state space both the stationary probability and
the mean hitting times are uniquely determined by finite linear equations.
Here the diagonal hitting times are zero. We derive the random-target
identity from those equations, without assumptions about periodicity.
-/

namespace Kemeny
open Finset Matrix
variable {V : Type} [Fintype V] {P : V → V → ℝ} {v : V → ℝ}

/-- A strictly positive stationary distribution, in row convention. -/
def Stationary (P : V → V → ℝ) (v : V → ℝ) : Prop :=
  (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ ∀ j, ∑ i, v i * P i j = v j

/-- The first-step equations for passage to a fixed target in each column. -/
def Passage (P H : V → V → ℝ) : Prop :=
  (∀ j, H j j = 0) ∧ ∀ i j, i ≠ j → H i j = 1 + ∑ k, P i k * H k j

/-- At a minimum of a superharmonic function every outgoing positive edge
leads to another minimum. -/
theorem superharmonic_constant (hp : Law P) (hi : Irreducible P) (u : V → ℝ)
    (hu : ∀ i, ∑ k, P i k * u k ≤ u i) (a b : V) : u a = u b := by
  obtain ⟨m, _, hmin⟩ := exists_min_image univ u ⟨a, mem_univ _⟩
  have h (j : V) : u j = u m := by
    induction hi m j with
    | refl => rfl
    | @tail i k _ hik ih =>
      have hz : ∑ l, P i l * (u l - u m) = 0 := by
        apply le_antisymm
        · simp_rw [mul_sub, sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
          linarith [hu i]
        · exact sum_nonneg fun l hl => mul_nonneg (hp.1 i l) (sub_nonneg.mpr (hmin l hl))
      have hk := (sum_eq_zero_iff_of_nonneg
        (fun l hl => mul_nonneg (hp.1 i l) (sub_nonneg.mpr (hmin l hl)))).mp hz k (mem_univ k)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hik.ne')
  exact (h a).trans (h b).symm

variable [DecidableEq V]

theorem inverse_rows (hp : Law P) (hv : ∑ i, v i = 1) (hm : 0 < oneMass P) (i : V) :
    ∑ j, (pinned P v)⁻¹ i j = 1 := by
  have ha : IsUnit (pinned P v).det := by rw [pinned_det hp hv]; exact hm.ne'.isUnit
  have e (k : V) : ∑ j, pinned P v k j = 1 := by
    simp [pinned, sum_add_distrib, sum_sub_distrib, Matrix.one_apply, hp.2, hv]
  have h : ∑ j, ((pinned P v)⁻¹ * pinned P v) i j = 1 := by
    rw [Matrix.nonsing_inv_mul _ ha]
    simp [Matrix.one_apply]
  simp only [Matrix.mul_apply] at h
  rw [Finset.sum_comm] at h
  simpa only [← Finset.mul_sum, e, mul_one] using h

theorem exists_stationary [Nonempty V] (hp : Law P) (hi : Irreducible P) :
    ∃ v, Stationary P v := by
  obtain ⟨r⟩ := ‹Nonempty V›
  let w : V → ℝ := fun i => if i = r then 1 else 0
  have hw : ∑ i, w i = 1 := by simp [w]
  have hm := hi.oneMass_pos hp
  have ha : IsUnit (pinned P w).det := by rw [pinned_det hp hw]; exact hm.ne'.isUnit
  let B := (pinned P w)⁻¹
  have hb : ∑ i, B r i = 1 := inverse_rows hp hw hm r
  refine ⟨B r, ?_, hb, ?_⟩
  · intro j
    have e (i : V) : B i j - (∑ k, P i k * B k j) + B r j = if i = j then 1 else 0 := by
      have h : pinned P w * B = 1 := Matrix.mul_nonsing_inv _ ha
      rw [pinned, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul] at h
      have hij := congrArg (fun A : Matrix V V ℝ => A i j) h
      simpa [Matrix.mul_apply, Matrix.one_apply, w] using hij
    by_contra! h
    have eq := superharmonic_constant hp hi (fun i => B i j) (fun i => by
      have he := e i
      split at he <;> linarith)
    have hs : ∑ k, P j k * B k j = B j j := by
      simp_rw [fun k => eq k j, ← Finset.sum_mul, hp.2, one_mul]
    have he := e j
    rw [hs, ite_eq_left rfl] at he
    linarith
  · intro j
    have h : B * pinned P w = 1 := Matrix.nonsing_inv_mul _ ha
    rw [pinned, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one] at h
    have hrj := congrArg (fun A : Matrix V V ℝ => A r j) h
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, of_apply,
      replicateRow_apply, ← Finset.sum_mul, hb, one_mul, Matrix.one_apply] at hrj
    simp only [w, eq_comm (a := j) (b := r)] at hrj
    linarith


theorem stationary_inverse (hp : Law P) (hm : 0 < oneMass P) (hv : ∑ i, v i = 1)
    {w : V → ℝ} (hw : Stationary P w) :
    replicateRow V v * (pinned P v)⁻¹ = replicateRow V w := by
  have ha : IsUnit (pinned P v).det := by rw [pinned_det hp hv]; exact hm.ne'.isUnit
  have h : replicateRow V w * pinned P v = replicateRow V v := by
    rw [pinned, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    ext i j
    simp [Matrix.mul_apply, hw.2.2, ← Finset.sum_mul, hw.2.1]
  calc
    _ = replicateRow V w * pinned P v * (pinned P v)⁻¹ := congrArg (· * (pinned P v)⁻¹) h.symm
    _ = _ := Matrix.mul_nonsing_inv_cancel_right _ _ ha

theorem stationary_unique (hp : Law P) (hi : Irreducible P)
    {w : V → ℝ} (hv : Stationary P v) (hw : Stationary P w) : v = w := by
  funext i
  have : Nonempty V := ⟨i⟩
  have hm := hi.oneMass_pos hp
  have h := (stationary_inverse hp hm hv.2.1 hv).symm.trans (stationary_inverse hp hm hv.2.1 hw)
  exact congrArg (fun A : Matrix V V ℝ => A i i) h

/-- Relative column differences in the fundamental matrix. -/
noncomputable def meanTimes (P : V → V → ℝ) (v : V → ℝ) (i j : V) : ℝ :=
  ((pinned P v)⁻¹ j j - (pinned P v)⁻¹ i j) / v j

theorem meanTimes_passage (hp : Law P) (hi : Irreducible P) (hv : Stationary P v) :
    Passage P (meanTimes P v) := by
  refine ⟨fun j => by simp [meanTimes], ?_⟩
  intro i j hij
  have : Nonempty V := ⟨i⟩
  have hm := hi.oneMass_pos hp
  have ha : IsUnit (pinned P v).det := by rw [pinned_det hp hv.2.1]; exact hm.ne'.isUnit
  have h := Matrix.mul_nonsing_inv _ ha
  rw [pinned, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      ← pinned, stationary_inverse hp hm hv.2.1 hv] at h
  have he := congrArg (fun A : Matrix V V ℝ => A i j) h
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, of_apply,
    replicateRow_apply, Matrix.one_apply, ite_eq_right hij] at he
  unfold meanTimes
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, sum_sub_distrib, ← Finset.sum_mul,
    hp.2 i, one_mul]
  field_simp [(hv.1 j).ne']
  linarith

theorem tree_det_pos (hp : Law P) (hi : Irreducible P) (j : V) :
    0 < (cut P {j}).det := by
  rw [cut_det hp]
  obtain ⟨f, hw, hf⟩ := select_tree hp (fun i => hi i j)
  refine (sum_pos_iff_of_nonneg ?_).mpr ⟨f, mem_univ _, ?_⟩
  · intro g _
    split
    · exact wt_nonneg hp g
    · exact le_rfl
  · rw [ite_eq_left (mem_roots.mp hf)]
    exact hw

theorem passage_unique (hp : Law P) (hi : Irreducible P) {H H' : V → V → ℝ}
    (h : Passage P H) (h' : Passage P H') : H = H' := by
  funext i j
  have e (G : V → V → ℝ) (hg : Passage P G) :
      cut P {j} *ᵥ (fun k => G k j) = fun k => if k = j then 0 else 1 := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [cut, Matrix.mulVec, dotProduct, Matrix.one_apply, hg.1]
    · simp [cut, Matrix.mulVec, dotProduct, Matrix.one_apply, hk, sub_mul, sum_sub_distrib,
        hg.2 k j hk]
  have hcol := Matrix.mulVec_injective_of_det_ne_zero (tree_det_pos hp hi j).ne'
    ((e H h).trans (e H' h').symm)
  exact congrFun hcol i

theorem passage_average (hp : Law P) (hi : Irreducible P) (hv : Stationary P v)
    {H : V → V → ℝ} (h : Passage P H) (i : V) :
    ∑ j, v j * H i j = constant P := by
  have : Nonempty V := ⟨i⟩
  have hm := hi.oneMass_pos hp
  rw [passage_unique hp hi h (meanTimes_passage hp hi hv), constant_trace hp hv.2.1 hm]
  simp only [meanTimes, mul_div_cancel₀ _ (hv.1 _).ne', sum_sub_distrib,
    inverse_rows hp hv.2.1 hm, Matrix.trace, Matrix.diag_apply]

end Kemeny
