import Common

/-! The planar correction detects exact partitions. Identical weights
isolate a parity obstruction which disappears with one more dimension. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Spatial
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Finset I} {w r : I → ℝ} {z n : I → E}
variable {u v m : E} {D B : ℝ}
variable {R : ℝ} {e : E}

theorem discrepancy_zero (S : Finset I) (w : I → ℝ) :
    discrepancy S w = 0 ↔ ∃ T ⊆ S, 2*(∑ i ∈ T, w i) = ∑ i ∈ S, w i := by
  constructor
  · intro h
    obtain ⟨T,hT,he⟩ := best_signs S w
    exact ⟨T,hT,sub_eq_zero.mp (abs_eq_zero.mp (he.symm.trans h))⟩
  rintro ⟨T,hT,he⟩
  have h := discrepancy_le hT w
  rw [signedSum,he,sub_self,abs_zero] at h
  exact le_antisymm h (discrepancy_nonneg _ _)

theorem planar_partition (hp : Plane u v) (hw : Data S w r) (hr : Inside S r)
    (hD : 0 < D) :
    Reach S w r D (axial S w r) u ↔
      ∃ T ⊆ S, 2*(∑ i ∈ T, w i * r i) = ∑ i ∈ S, w i * r i := by
  rw [reach_plane hp hw hr hD (axial_nonneg hw hr),← discrepancy_zero]
  change _ ↔ discrepancy S (arm w r) = 0
  constructor
  · intro h
    nlinarith only [h,sq_nonneg (discrepancy S (arm w r))]
  intro h
  simp [h]

theorem residual_ones (h : 2 ≤ S.card) : residual S (fun _ => 1) = 0 := by
  refine le_antisymm (residual_le le_rfl ?_) (residual_nonneg _ _)
  intro i hi
  simp only [mul_one,sum_const,nsmul_eq_mul,add_zero]
  exact_mod_cast h

theorem discrepancy_ones (S : Finset I) :
    discrepancy S (fun _ => 1) = (S.card % 2 : ℕ) := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (Nat.div_le_self S.card 2)
  apply le_antisymm
  · apply (discrepancy_le hT (fun _ => 1)).trans_eq
    have he : 2*(T.card : ℝ) + (S.card % 2 : ℕ) = S.card := by
      exact_mod_cast (by omega : 2*T.card + S.card % 2 = S.card)
    have ht' : signedSum S (fun _ => 1) T = -((S.card % 2 : ℕ) : ℝ) := by
      simp only [signedSum,sum_const,nsmul_eq_mul,mul_one]
      linarith only [he]
    rw [ht',abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  obtain ⟨U,_,he⟩ := best_signs S (fun _ => 1)
  rw [he]
  simp only [signedSum,sum_const,nsmul_eq_mul,mul_one]
  rcases (show 2*U.card + S.card % 2 ≤ S.card ∨ S.card + S.card % 2 ≤ 2*U.card by omega)
    with h|h
  · have h' : 2*(U.card : ℝ) + (S.card % 2 : ℕ) ≤ S.card := by exact_mod_cast h
    exact (show ((S.card % 2 : ℕ) : ℝ) ≤ -_ by linarith only [h']).trans (neg_le_abs _)
  have h' : (S.card : ℝ) + (S.card % 2 : ℕ) ≤ 2*U.card := by exact_mod_cast h
  exact (show ((S.card % 2 : ℕ) : ℝ) ≤ _ by linarith only [h']).trans (le_abs_self _)

theorem parity_threshold (hp : Plane u v) (S : Finset I)
    (hD : 0 < D) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    Reach S (fun _ => 1) (fun _ => R/D) D B u ↔ D ≤ R ∨
      ((S.card : ℝ)^2-B^2)*D^2 ≤
        ((S.card : ℝ)^2-((S.card % 2 : ℕ) : ℝ)^2)*R^2 := by
  rw [common_plane hp (fun _ _ => zero_le_one) hD hR hB,discrepancy_ones,
    sum_const,nsmul_eq_mul,mul_one]

theorem uniform_space (hf : Frame u v e) (hs : 2 ≤ S.card)
    (hD : 0 < D) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    Reach S (fun _ => 1) (fun _ => R/D) D B u ↔ D ≤ R ∨
      ((S.card : ℝ)^2-B^2)*D^2 ≤ (S.card : ℝ)^2*R^2 := by
  rw [common_space hf (fun _ _ => zero_le_one) hD hR hB,residual_ones hs,
    sum_const,nsmul_eq_mul,mul_one]
  simp

end Spatial
