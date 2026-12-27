import Stability

/-! At the true contamination threshold every positive report must
be tangent if another positive report is present. This also covers
strictly positive transverse discrepancy. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {x y a : E} {s t : ℝ}
variable {K : ℝ}

def Floor (S : Finset I) (w r : I → ℝ) (u : E) (K : ℝ) : Prop :=
  ∀ n : I → E, (∀ i ∈ S, Cap u (r i) (n i)) → K ≤ ‖sumVec S w n‖^2

theorem floor_space {e : E} (hf : Frame u v e) (hw : Data S w r) (hr : Inside S r) :
    Floor S w r u (axial S w r ^ 2 + residual S (arm w r)^2) := by
  intro n hn
  have h := (reach_caps hf.1 one_pos (norm_nonneg _) hw hr).mpr ⟨n,hn,le_rfl⟩
  exact (reach_space hf hw hr one_pos (norm_nonneg _)).mp h

theorem floor_plane (hp : Plane u v) (hw : Data S w r) (hr : Inside S r) :
    Floor S w r u (axial S w r ^ 2 + discrepancy S (arm w r)^2) := by
  intro n hn
  have h := (reach_caps hp.1 one_pos (norm_nonneg _) hw hr).mpr ⟨n,hn,le_rfl⟩
  exact (reach_plane hp hw hr one_pos (norm_nonneg _)).mp h

theorem coordinate_gap [DecidableEq I] (hu : ‖u‖ = 1) (hv : Side u v)
    (hw : Data S w r) (hr : Inside S r) (hK : Floor S w r u K)
    (hn : ∀ i ∈ S, Cap u (r i) (n i)) {j : I} (hj : j ∈ S) :
    2*w j*axial (S.erase j) w r*(⟪u,n j⟫-cosine (r j)) ≤ ‖sumVec S w n‖^2-K := by
  have hs := erase_subset j S
  have hr' : Data (S.erase j) w r := fun i hi => hw i (hs hi)
  have h₁ := axial_bound hr' (n := n) (fun i hi => hn i (hs hi))
  obtain ⟨x,hx,he⟩ := push_excess hu hv (hn j hj) (hw j hj).2 (hr j hj)
    (sumVec (S.erase j) w n) (hw j hj).1
  let m i := if i = j then tangent u (r j) x else n i
  have hm : ∀ i ∈ S, Cap u (r i) (m i) := by
    intro i hi
    by_cases e : i = j
    · subst i
      simpa [m] using tangent_cap hu hx (hw j hj).2 (hr j hj)
    simpa [m,e] using hn i hi
  have heq : sumVec (S.erase j) w m = sumVec (S.erase j) w n :=
    sum_congr rfl fun i hi => by simp [m,(mem_erase.mp hi).1]
  have hsplit (a : I → E) : sumVec S w a = sumVec (S.erase j) w a + w j • a j :=
    (sum_erase_add S _ hj).symm
  have hl := hK m hm
  rw [hsplit,heq,show m j = tangent u (r j) x by simp [m]] at hl
  rw [hsplit]
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (hw j hj).1 (sub_nonneg.mpr (hn j hj).2))
  linarith only [he,hl,h₂]

theorem sharp_contact [DecidableEq I] (hu : ‖u‖ = 1) (hv : Side u v)
    (hw : Data S w r) (hr : Inside S r) (hK : Floor S w r u K)
    (hD : 0 < D) (hB : 0 ≤ B) (hz : Bounds S r D z) (hm : Held S w z (D • u) B)
    {i : I} (hi : i ∈ S) :
    w i * axial (S.erase i) w r * contactLoss D u (r i) (z i) ≤ D^2*(B^2-K) := by
  let n j := ray (D • u-z j)
  have hn (j) (hj : j ∈ S) : Cap u (r j) (n j) :=
    ray_cap hu hD (hw j hj).2 (hr j hj) (hz j hj)
  have he : ‖sumVec S w n‖ ≤ B :=
    force_of_held (fun j hj => (hw j hj).1) (bounds_away hu hD hr hz) hB hm
  have h₁ := coordinate_gap hu hv hw hr hK hn hi
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hp : 0 ≤ axial (S.erase i) w r :=
    axial_nonneg (fun j hj => hw j (mem_erase.mp hj).2) (fun j hj => hr j (mem_erase.mp hj).2)
  have h₃ := mul_le_mul_of_nonneg_left (contact_control hu hD (hw i hi).2 (hr i hi) (hz i hi))
    (mul_nonneg (hw i hi).1 hp)
  unfold n at *
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (sq_nonneg D),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg D)]

theorem threshold_contact [DecidableEq I] (hu : ‖u‖ = 1) (hv : Side u v)
    (hw : Data S w r) (hr : Inside S r) (hK : Floor S w r u (B^2))
    (hD : 0 < D) (hB : 0 ≤ B) (hz : Bounds S r D z) (hm : Held S w z (D • u) B)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i) (hp : 0 < w i) (hq : 0 < w j) :
    ‖z i‖ = D*r i ∧ z i = contact D u (ray (D • u-z i)) := by
  have h := sharp_contact hu hv hw hr hK hD hB hz hm hi
  rw [sub_self,mul_zero] at h
  have h₁ : 0 < axial (S.erase i) w r := by
    apply lt_of_lt_of_le (mul_pos hq (cosine_pos (hw j hj).2 (hr j hj)))
    apply single_le_sum _ (mem_erase.mpr ⟨hne,hj⟩)
    intro k hk
    have hs := (mem_erase.mp hk).2
    exact mul_nonneg (hw k hs).1 (cosine_pos (hw k hs).2 (hr k hs)).le
  have he := nonpos_of_mul_nonpos_right h (mul_pos hp h₁)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hz i hi) 2
  unfold contactLoss at he
  have h₃ := sq_nonneg ‖z i - contact D u (ray (D • u-z i))‖
  refine ⟨?_,?_⟩
  · exact (pow_left_inj₀ (norm_nonneg _) ((norm_nonneg _).trans (hz i hi))
      (by decide : 2 ≠ 0)).mp (by linarith only [he,h₂,h₃])
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [he,h₂,h₃,norm_nonneg (z i - contact D u (ray (D • u-z i)))]

end Spatial
