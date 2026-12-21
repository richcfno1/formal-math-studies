import Fourth
import Innovation
import Examples
import Moment
import RateCertificate

/-! # Re-pairing and normalized test kernels for block partitions -/

namespace BlockBound
open Finset
noncomputable section
variable {α I E D : Type} [DecidableEq α] [Fintype I] [DecidableEq I]
  [Fintype E] [Nonempty E] [DecidableEq D]

theorem paired_innovation {F : Finset (Finset α)} [Nonempty ↥F] (uc : UC F)
    (g : α → I) (hs : Sparse (touches g F))
    (tag : ↥F → D) (C : ↥F → Finset I)
    (refineS : ∀ x y, tag x = tag y → touches g F x = touches g F y)
    (vary : ∀ x y i, tag x = tag y → i ∉ C x → contents g F x i = contents g F y i)
    (l r : E → ↥F) (had : Admissible (touches g F) C l r) (b : ℝ) (hb : 0 ≤ b)
    (a : ↥F → I → ℝ) (e : I → ℝ)
    (diag : ∀ i, mean (fun x => a x i * signBit (touches g F) x i) = e i)
    (sq : ∀ i, mean (fun x => (a x i)^2) = e i - (e i)^2)
    (orth : ∀ i j, i ≠ j → mean (fun x => a x i * a x j) = 0)
    (tri : ∀ i j, i ≠ j →
      mean (fun x => a x i * signBit (touches g F) x j) *
      mean (fun x => a x j * signBit (touches g F) x i) = 0)
    (t B : ℝ) (ht : 0 < t) (hB : fourth (innov (touches g F) a) ≤ B) :
    residual tag t B ^ 2 ≤
      ((Fintype.card I : ℝ) + 1 - 2 * ∑ i, e i) * budget (touches g F) tag l r b := by
  obtain ⟨V,d,hq⟩ := innov_form (touches g F) a
  rw [← innov_dim (touches g F) a e diag sq orth tri]
  exact (residual_le tag _ t B ht hB).trans
    (family_test uc g hs tag C refineS vary l r had b hb V d _ hq t ht.le)

/-- With a fixed budget for the output alphabet, the overhead is one bit. -/
theorem entropy_transport {F : Finset (Finset α)} [Nonempty ↥F] (uc : UC F)
    (g : α → I) (hs : Sparse (touches g F))
    (tag : ↥F → D) (C : ↥F → Finset I)
    (refineS : ∀ x y, tag x = tag y → touches g F x = touches g F y)
    (vary : ∀ x y i, tag x = tag y → i ∉ C x → contents g F x i = contents g F y i)
    (l r : E → ↥F) (had : Admissible (touches g F) C l r) :
    let L := Real.log F.card
    let k := (Fintype.card I : ℝ)
    L^2 ≤ (k+1) * ((L+2*(k*Real.log 2)) * info tag -
      L * (info (fun t => touches g F (l t) ∪ touches g F (r t)) - Real.log 2)) := by
  intro L k
  have b : k * Real.log 2 = Real.log (Fintype.card (Finset I)) := by
    rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hp : 0 < (Fintype.card (Finset I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hz : overhead I (k * Real.log 2) = Real.log 2 := by
    rw [overhead,b,Real.exp_neg,Real.exp_log hp,mul_inv_cancel₀ hp.ne']
    norm_num
  have h := family_bound uc g hs tag C refineS vary l r had (k * Real.log 2)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  simpa only [budget,Fintype.card_coe,hz,L] using h

end
end BlockBound

namespace BlockBound
open Finset
noncomputable section
variable {α I E D : Type} [DecidableEq α] [Fintype I] [LinearOrder I]
  [Fintype E] [Nonempty E] [DecidableEq D]

/-- Concrete version for every choice of block order. Neither moment
estimates nor matrix identities are required of the caller. -/
theorem predicted_transport {F : Finset (Finset α)} [Nonempty ↥F] (uc : UC F)
    (g : α → I) (hs : Sparse (touches g F))
    (tag : ↥F → D) (C : ↥F → Finset I)
    (refineS : ∀ x y, tag x = tag y → touches g F x = touches g F y)
    (vary : ∀ x y i, tag x = tag y → i ∉ C x → contents g F x i = contents g F y i)
    (l r : E → ↥F) (had : Admissible (touches g F) C l r) (b : ℝ) (hb : 0 ≤ b)
    (t : ℝ) (ht : 0 < t) :
    residual tag t (192 * (Fintype.card I : ℝ)^2) ^ 2 ≤
      ((Fintype.card I : ℝ) + 1 - 2 * ∑ i, variance (touches g F) i /
        (1 + variance (touches g F) i)) * budget (touches g F) tag l r b := by
  let S := touches g F
  exact paired_innovation uc g hs tag C refineS vary l r had b hb (coeff S)
    (fun i => variance S i / (1+variance S i)) (coeff_diag S) (coeff_sq S)
    (coeff_orth S) (coeff_tri S) t _ ht (innovation_fourth S)

end
end BlockBound
