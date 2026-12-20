import Block

open Finset
namespace Clusteron
noncomputable section

variable {K : Type} [Field K]

theorem run_sum {w : ℤ → K} (hw : Resolvent w) {n a b : ℕ} {h : State} {g : ℤ}
    (hab : a ≤ b) (hb : b < n)
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b)) :
    (∑ k ∈ Ico a b, w (h k) * w (h (k+1))) =
      (↑(b-a) : K) * w (h a) * w (h b) := by
  have h1 : (∑ k ∈ Ico a b, w (h k) * w (h (k+1))) =
      ∑ k ∈ Ico a b, ((-w (h (k+1))) - (-w (h k))) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hA := (H k (by omega)).mpr ⟨hk.1,hk.2.le⟩
    have hB := (H (k+1) (by omega)).mpr ⟨by omega,hk.2⟩
    unfold key at hA hB
    rw [show -w (h (k+1)) - -w (h k) = w (h k) - w (h (k+1)) by ring,hw.diff,
      ← Int.cast_sub,show h (k+1) - h k = 1 by omega,Int.cast_one,one_mul]
  have hA := (H a (by omega)).mpr ⟨le_rfl,hab⟩
  have hB := (H b hb).mpr ⟨hab,le_rfl⟩
  unfold key at hA hB
  rw [h1,sum_Ico_sub (fun k => -w (h k)) hab,
    show -w (h b) - -w (h a) = w (h a) - w (h b) by ring,hw.diff,
    ← Int.cast_sub,show h b - h a = ↑(b-a) by omega,Int.cast_natCast]

theorem run_mean {w : ℤ → K} (hw : Resolvent w) {n a b : ℕ} {h : State} {g : ℤ}
    (hab : a ≤ b) (hb : b < n)
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b)) :
    (∑ k ∈ Ico a b, potential w n (move h k)) =
      ∑ _k ∈ Ico a b, potential w n h := by
  apply mul_right_cancel₀ (hw.nz (h b))
  apply mul_right_cancel₀ (hw.nz (h a))
  rw [mul_right_comm _ (w (h b)),mul_right_comm _ (w (h b)),sum_mul,sum_mul]
  have A := sum_congr (s₁ := Ico a b) rfl (fun k hk => potential_move w hb H hk)
  rw [A,sum_const,nsmul_eq_mul,Nat.card_Ico]
  simp_rw [mul_assoc (potential w n h)]
  rw [← mul_sum,run_sum hw hab hb H]
  ring

theorem harmonic {w : ℤ → K} (hw : Resolvent w) {n : ℕ} {h : State} (v : Valid n h) :
    (∑ k ∈ choices n h, potential w n (move h k)) =
      (choices n h).card * potential w n h := by
  let s := (range n).image (key h)
  have hs (k : ℕ) (hk : k ∈ choices n h) : key h k ∈ s :=
    mem_image.mpr ⟨k,(mem_filter.mp hk).1,rfl⟩
  rw [← nsmul_eq_mul,← sum_const,← sum_fiberwise_of_maps_to hs,
    ← sum_fiberwise_of_maps_to hs (fun _ => potential w n h)]
  refine sum_congr rfl fun g hg => ?_
  obtain ⟨i,hi,he⟩ := mem_image.mp hg
  have hB : (block n h g).Nonempty := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  obtain ⟨a,b,hab,hb,H⟩ := block_bounds v hB
  rw [cut_block hb H]
  exact run_mean hw hab hb H

end
end Clusteron
