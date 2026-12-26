import Minimizers

/-! Welfare at bounded exchange distance and without an overlap restriction. -/

namespace Approval
open Finset
noncomputable section

variable {a : ℕ → ℝ} {r d R D k s : ℕ}

theorem den_mono (ha : Regular a) (hk : d+r = D+R) (hl : d ≤ D) (s : ℕ) :
    den r d s (a s) ≤ den R D s (a s) := by
  have he : (d : ℝ) + r = D + (R : ℝ) := by exact_mod_cast hk
  have h1 : (d : ℝ) + (min r s : ℕ) ≤ D + ((min R s : ℕ) : ℝ) := by
    exact_mod_cast (show d + min r s ≤ D + min R s by omega)
  unfold den
  linarith only [mul_nonneg (sub_nonneg.mpr (ha.le_one s)) (sub_nonneg.mpr h1),
    congrArg (fun x => a s * x) he]

theorem distance_mono (ha : Regular a) (hd : 0 < d) (hk : d+r = D+R) (hl : d ≤ D) :
    profile a R D ≤ profile a r d := by
  have hD := hd.trans_le hl
  apply (admissible ha hd).mpr
  intro s hs
  have he : num r d s (a s) = num R D s (a s) := by
    rw [num, num, ← Nat.cast_add, ← Nat.cast_add, hk]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (den_mono ha hk hl s) (profile_pos ha hD _).le).trans
    ((admissible ha hD).mp le_rfl _ (hs.trans_eq hk))

/-- The utility comparison holds for every rival, even a suboptimal one. -/
theorem within_distance {C V : Type} [DecidableEq C] [Fintype V]
    {A : V → Finset C} {W U : Finset C} (ha : Regular a) (hw : Stable a A W)
    (hD : 0 < D) (hW : W.card = D+R) (hU : U.card = D+R) (hl : (W \ U).card ≤ D) :
    profile a R D * welfare A U ≤ welfare A W := by
  rcases Nat.eq_zero_or_pos (W \ U).card with he | hd
  · have hs : W ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)
    have h := eq_of_subset_of_card_le hs (hU.trans hW.symm).le
    rw [h]
    exact mul_le_of_le_one_left (welfare_nonneg _ _) (profile_le_one ha hD R)
  · have h := card_sdiff_add_card_inter W U
    have shape : Shape W U (W ∩ U).card (W \ U).card :=
      ⟨h.symm, hU.trans (hW.symm.trans h.symm), rfl⟩
    exact (mul_le_mul_of_nonneg_right (distance_mono ha hd (h.trans hW) hl)
      (welfare_nonneg _ _)).trans (stable_bound shape ha hd hw)

/-- `atMost a k D` contains all ratios against efficient committees obtained
by replacing at most D names of a winning k-seat committee. -/
def atMost (a : ℕ → ℝ) (k D : ℕ) : Set ℝ :=
  {q | ∃ r d, d+r = k ∧ d ≤ D ∧ q ∈ ratios a r d}

theorem atMost_lower (ha : Regular a) (hD : 0 < D) (R : ℕ) :
    profile a R D ∈ lowerBounds (atMost a (D+R) D) := by
  rintro q ⟨r,d,he,h, C,V,_,_,_,A,W,U,hs,hw,_,hu,rfl⟩
  exact (le_div_iff₀ hu).mpr (within_distance ha hw.stable hD (hs.1.trans he)
    (hs.2.1.trans he) (hs.left.trans_le h))

theorem distance_exact (ha : Regular a) (hD : 0 < D) (R : ℕ) :
    IsGLB (atMost a (D+R) D) (profile a R D) :=
  ⟨atMost_lower ha hD R, fun _ h =>
    (exact_profile ha R hD).2 fun _ hq => h ⟨R,D,rfl,le_rfl,hq⟩⟩

theorem pav_distance (hD : 0 < D) (R : ℕ) :
    IsLeast (atMost harm (D+R) D) (profile harm R D) :=
  ⟨⟨R,D,rfl,le_rfl,(harmonic_exact R hD).1⟩, atMost_lower harm_regular hD R⟩

theorem pav_value (hk : 0 < k) (hlo : s*(s+1) ≤ k+1) (hhi : k+1 ≤ (s+1)*(s+2)) :
    IsLeast (atMost harm k k) (((k : ℝ) + (s : ℝ)^2) / (k * (s+1 : ℝ))) := by
  have hs : s ≤ k := by nlinarith
  have he := (unrestricted_contact hk hs).mpr ⟨hlo,hhi⟩
  have h := pav_distance hk 0
  rw [← he, harmonic_piece hk] at h
  have hnum : ((k : ℝ) + (s : ℝ)^2) / (k * (s+1 : ℝ)) =
      (top (k+0) s : ℝ) / base 0 k s := by
    simp [top, base]
    ring
  rw [hnum]
  exact h

end
end Approval
