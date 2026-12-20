import Spectral

open Finset
namespace Clusteron
noncomputable section

variable {K : Type} [Field K]

theorem potential_move (w : ℤ → K) {n a b k : ℕ} {h : State} {g : ℤ}
    (hb : b < n) (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b))
    (hk : k ∈ Ico a b) :
    potential w n (move h k) * w (h a) * w (h b) =
      potential w n h * w (h k) * w (h (k+1)) := by
  rw [mem_Ico] at hk
  have keyK := (H k (by omega)).mpr ⟨hk.1,hk.2.le⟩
  let f (i : ℕ) := w (h i)
  let u (i : ℕ) := w (move h k i)
  have L : (∏ i ∈ Ico a (k+1), u i) * f a =
      (∏ i ∈ Ico a (k+1), f i) * f (k+1) := by
    rw [← left_shift f hk.1]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    unfold u f
    have k1 := (H i (by omega)).mpr ⟨hi.1,by omega⟩
    have k2 := (H (i+1) (by omega)).mpr ⟨by omega,by omega⟩
    rw [move_block H keyK i (by omega),ite_eq_left ((H i (by omega)).mp k1),
      ite_eq_left (show i ≤ k by omega)]
    unfold key at k1 k2
    rw [show h i + 1 = h (i+1) by omega]
  have R : (∏ i ∈ Ico (k+1) (b+1), u i) * f b =
      (∏ i ∈ Ico (k+1) (b+1), f i) * f k := by
    rw [← right_shift f hk.2]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    unfold u f
    have k1 := (H i (by omega)).mpr ⟨by omega,by omega⟩
    have k2 := (H (i-1) (by omega)).mpr ⟨by omega,by omega⟩
    rw [move_block H keyK i (by omega),ite_eq_left ((H i (by omega)).mp k1),
      ite_eq_right (show ¬i ≤ k by omega)]
    unfold key at k1 k2
    rw [show h i - 1 = h (i-1) by omega]
  have A : (∏ i ∈ range a, u i) = ∏ i ∈ range a, f i := by
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold u f
    rw [move_block H keyK i (by omega),ite_eq_right (by omega)]
  have B : (∏ i ∈ Ico (b+1) n, u i) = ∏ i ∈ Ico (b+1) n, f i := by
    refine prod_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    unfold u f
    rw [move_block H keyK i hi.2,ite_eq_right (by omega)]
  have split (p : ℕ → K) : (∏ i ∈ range n, p i) =
      (∏ i ∈ range a, p i) * (∏ i ∈ Ico a (k+1), p i) *
      (∏ i ∈ Ico (k+1) (b+1), p i) * ∏ i ∈ Ico (b+1) n, p i := by
    rw [prod_range_mul_prod_Ico _ (show a ≤ k+1 by omega),
      prod_range_mul_prod_Ico _ (show k+1 ≤ b+1 by omega),prod_range_mul_prod_Ico _ hb]
  change (∏ i ∈ range n, u i) * f a * f b =
    (∏ i ∈ range n, f i) * f k * f (k+1)
  rw [split u,split f,A,B]
  calc
    _ = (∏ i ∈ range a, f i) * ((∏ i ∈ Ico a (k+1), u i) * f a) *
        ((∏ i ∈ Ico (k+1) (b+1), u i) * f b) * ∏ i ∈ Ico (b+1) n, f i := by ac_rfl
    _ = _ := by rw [L,R];ac_rfl

end
end Clusteron
