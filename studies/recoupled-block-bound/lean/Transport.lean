import Transfer
import Tagged

namespace BlockBound
open Finset
noncomputable section

variable {Ω I E : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype E]

variable [Nonempty Ω] [Nonempty E] {D : Type} [DecidableEq D]

def overhead (I : Type) [Fintype I] (b : ℝ) :=
  Real.log (1 + (Fintype.card (Finset I) : ℝ) * Real.exp (-b))

def budget (S : Ω → Finset I) (tag : Ω → D) (l r : E → Ω) (b : ℝ) :=
  let L := Real.log (Fintype.card Ω)
  (L+2*b) * info tag - L * (info (fun t => S (l t) ∪ S (r t)) - overhead I b)

/-- The moment on the left always uses independent inputs. The subtractive
term uses the output of an arbitrary admissible pairing. -/
theorem transported_square (S : Ω → Finset I) (hs : Sparse S)
    (tag : Ω → D) (C : Ω → Finset I) (W : Ω → I → ℝ)
    (p : ∀ x i, 0 ≤ W x i)
    (e : ∀ x, (∑ i, W x i) = Real.log (count tag (tag x)))
    (loc : ∀ x i, i ∉ C x → W x i = 0)
    (joint : ∀ x y, reveal S W x y + reveal S W y x ≤ Real.log (count S (S x ∪ S y)))
    (closed : ∀ x y, 0 < count S (S x ∪ S y))
    (l r : E → Ω) (had : Admissible S C l r) (b : ℝ) (hb : 0 ≤ b) :
    let L := Real.log (Fintype.card Ω)
    mean (fun z : Ω × Ω =>
      (L - reveal S W z.1 z.2 - reveal S W z.2 z.1)^2) ≤ budget S tag l r b := by
  intro L
  let R (x y) := L - reveal S W x y - reveal S W y x
  have lp : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have up (x y) : R x y ≤ L := by
    have pos (x y) : 0 ≤ reveal S W x y :=
      sum_nonneg fun i _ => mul_nonneg (p x i) (by unfold absent; split <;> norm_num)
    exact (sub_le_self _ (pos y x)).trans (sub_le_self _ (pos x y))
  have maxL (x y) : reveal S W x y + reveal S W y x ≤ L := by
    exact (joint _ _).trans (Real.log_le_log (Nat.cast_pos.mpr (closed x y))
      (Nat.cast_le.mpr ((card_filter_le _ _).trans card_univ.le)))
  have lpR (x y) : 0 ≤ R x y := by
    unfold R
    linarith only [maxL x y]
  have est (z : Ω × Ω) : (R z.1 z.2)^2 ≤
      (L+2*b)*R z.1 z.2 - L * min (R z.1 z.2) (2*b) :=
    cell_sq (min_le_left _ _) (min_le_right _ _) (lpR _ _) (up _ _)
  have hsq := mean_le est
  rw [mean_minus,mean_scale,mean_scale] at hsq
  apply hsq.trans
  unfold budget
  apply sub_le_sub
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mean_pair R]
    exact tag_average tag S hs W p e
  apply mul_le_mul_of_nonneg_left _ lp
  have hcap := cap_transfer S C l r had _ (reveal_visible S C W loc) L b hb maxL R
    (fun _ _ => rfl)
  apply le_trans _ hcap
  apply sub_le_iff_le_add.mpr
  refine capped_info S _ _ b (fun t => closed _ _) ?_
  intro t
  change L - _ ≤ L - _ - _
  linarith only [joint (l t) (r t)]

end
end BlockBound
