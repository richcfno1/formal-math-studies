import Projection
import Mathlib.Tactic.Choose

/-! Simultaneous reduction to tangent rays for any finite set of reports. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}

def axial (S : Finset I) (w r : I → ℝ) := ∑ i ∈ S, w i * cosine (r i)

def arm (w r : I → ℝ) (i : I) := w i * r i

theorem axial_nonneg (hw : Data S w r) (hr : Inside S r) : 0 ≤ axial S w r :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (cosine_pos (hw i hi).2 (hr i hi)).le

theorem sum_inner_axis (u : E) (w : I → ℝ) (n : I → E) (S : Finset I) :
    ⟪u,sumVec S w n⟫ = ∑ i ∈ S, w i * ⟪u,n i⟫ := by
  simp only [sumVec,inner_sum,real_inner_smul_right]

theorem axial_bound (hw : Data S w r) (hn : ∀ i ∈ S, Cap u (r i) (n i)) :
    axial S w r ≤ ⟪u,sumVec S w n⟫ := by
  rw [sum_inner_axis]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hn i hi).2 (hw i hi).1

theorem round_subset (hu : ‖u‖ = 1) (hv : Side u v) (hw : Data S w r) (hr : Inside S r)
    (hn : ∀ i ∈ S, Cap u (r i) (n i)) (T : Finset I) (hT : T ⊆ S) :
    ∃ m : I → E, (∀ i ∈ S, Cap u (r i) (m i)) ∧
      (∀ i ∈ T, ∃ z, Side u z ∧ m i = tangent u (r i) z) ∧
      ‖sumVec S w m‖ ≤ ‖sumVec S w n‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨n,hn,by simp,le_rfl⟩
  | @insert j T hj ih =>
    obtain ⟨m,hm,ht,hle⟩ := ih (Subset.trans (subset_insert _ _) hT)
    have hs := hT (mem_insert_self j T)
    have hsub := erase_subset j S
    have h₁ : Data (S.erase j) w r := fun i hi => hw i (hsub hi)
    have h₂ : Inside (S.erase j) r := fun i hi => hr i (hsub hi)
    have hy := (axial_nonneg h₁ h₂).trans (axial_bound h₁ (fun i hi => hm i (hsub hi)))
    obtain ⟨x,hx,he⟩ := push_boundary hu hv (hm j hs) (hw j hs).2 (hr j hs) hy (hw j hs).1
    let m' i := if i = j then tangent u (r j) x else m i
    refine ⟨m',?_,?_,le_trans ?_ hle⟩
    · intro i hi
      by_cases e : i = j
      · subst i
        simpa [m'] using tangent_cap hu hx (hw j hs).2 (hr j hs)
      simpa [m',e] using hm i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x,hx,by simp [m']⟩
      have hh : i ≠ j := by rintro rfl; contradiction
      simpa [m',hh] using ht i hi
    have heq : sumVec (S.erase j) w m' = sumVec (S.erase j) w m :=
      sum_congr rfl fun i hi => by simp [m',(mem_erase.mp hi).1]
    have hsplit (a : I → E) : sumVec S w a = sumVec (S.erase j) w a + w j • a j :=
      (sum_erase_add S _ hs).symm
    rw [hsplit,hsplit m,heq,show m' j = tangent u (r j) x by simp [m']]
    exact he

theorem all_tangent (hu : ‖u‖ = 1) (hv : Side u v) (hw : Data S w r) (hr : Inside S r)
    (hn : ∀ i ∈ S, Cap u (r i) (n i)) :
    ∃ z : I → E, (∀ i ∈ S, Side u (z i)) ∧
      ‖sumVec S w (fun i => tangent u (r i) (z i))‖ ≤ ‖sumVec S w n‖ := by
  classical
  obtain ⟨m,_,hm,he⟩ := round_subset hu hv hw hr hn S (Subset.rfl)
  have h (i : I) : ∃ z : E, Side u z ∧ (i ∈ S → m i = tangent u (r i) z) := by
    by_cases hi : i ∈ S
    · obtain ⟨z,hz,h'⟩ := hm i hi
      exact ⟨z,hz,fun _ => h'⟩
    exact ⟨v,hv,fun hi' => (hi hi').elim⟩
  choose z hz heq using h
  refine ⟨z,fun i _ => hz i,?_⟩
  have hh : sumVec S w m = sumVec S w (fun i => tangent u (r i) (z i)) :=
    sum_congr rfl fun i hi => congrArg (fun x => w i • x) (heq i hi)
  rwa [← hh]

theorem tangent_sum (hu : ‖u‖ = 1) (hz : ∀ i ∈ S, Side u (z i)) (w r : I → ℝ) :
    ‖sumVec S w (fun i => tangent u (r i) (z i))‖^2 =
      axial S w r ^ 2 + ‖sumVec S (arm w r) z‖^2 := by
  have he : sumVec S w (fun i => tangent u (r i) (z i)) =
      axial S w r • u + sumVec S (arm w r) z := by
    simp only [sumVec,tangent,smul_add,smul_smul,sum_add_distrib,axial,sum_smul,arm]
  have ht : ⟪u,sumVec S (arm w r) z⟫ = 0 := by
    rw [sum_inner_axis]
    exact sum_eq_zero fun i hi => by rw [(hz i hi).2,mul_zero]
  rw [he,norm_add_sq_real,real_inner_smul_left,ht,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem reach_tangent (hu : ‖u‖ = 1) (hv : Side u v) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) (hB : 0 ≤ B) :
    Reach S w r D B u ↔ ∃ z : I → E, (∀ i ∈ S, Side u (z i)) ∧
      axial S w r ^ 2 + ‖sumVec S (arm w r) z‖^2 ≤ B^2 := by
  rw [reach_caps hu hD hB hw hr]
  constructor
  · rintro ⟨n,hn,he⟩
    obtain ⟨z,hz,h⟩ := all_tangent hu hv hw hr hn
    exact ⟨z,hz,by rw [← tangent_sum hu hz]; exact pow_le_pow_left₀ (norm_nonneg _) (h.trans he) _⟩
  rintro ⟨z,hz,h⟩
  rw [← tangent_sum hu hz] at h
  exact ⟨_,fun i hi => tangent_cap hu (hz i hi) (hw i hi).2 (hr i hi),
    (pow_le_pow_iff_left₀ (norm_nonneg _) hB (by decide : 2 ≠ 0)).mp h⟩

end Spatial
