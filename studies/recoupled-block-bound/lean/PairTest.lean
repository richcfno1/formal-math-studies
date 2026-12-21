import Transport
import TestKernel

namespace BlockBound
open Finset
noncomputable section

variable {Ω I E : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype E]

variable [Nonempty Ω] [Nonempty E] {D : Type} [DecidableEq D]

def dimension (I : Type) [Fintype I] (Q : Ω → Ω → ℝ) : ℝ :=
  (Fintype.card I : ℝ) + 1 - 2 * mean (fun x => Q x x) +
    mean (fun z : Ω × Ω => (Q z.1 z.2)^2)

def remaining (tag : Ω → D) (Q : Ω → Ω → ℝ) (t : ℝ) : ℝ :=
  let L := Real.log (Fintype.card Ω)
  max 0 (L - t * info tag - L * mean (fun z : Ω × Ω => max 0 (Q z.1 z.2 - t)))

omit [Nonempty Ω] in
theorem test_loss (tag : Ω → D) (Q R : Ω → Ω → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (rangeR : ∀ x y, 0 ≤ R x y ∧ R x y ≤ Real.log (Fintype.card Ω))
    (mu : mean (fun z : Ω × Ω => R z.1 z.2) ≤ info tag) :
    remaining tag Q t ^ 2 ≤
      (Real.log (Fintype.card Ω) -
        mean (fun z : Ω × Ω => Q z.1 z.2 * R z.1 z.2)) ^ 2 := by
  let L := Real.log (Fintype.card Ω)
  have pt (z : Ω × Ω) : Q z.1 z.2 * R z.1 z.2 ≤
      t * R z.1 z.2 + L * max 0 (Q z.1 z.2 - t) := by
    obtain ⟨lo, hi⟩ := rangeR z.1 z.2
    change _ ≤ L at hi
    have e := mul_le_mul (le_max_right (0:ℝ) (Q z.1 z.2 - t)) hi lo (le_max_left _ _)
    linarith
  have bound := mean_le pt
  rw [mean_plus,mean_scale,mean_scale] at bound
  apply sq_le_sq.mpr
  unfold remaining
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  change L - _ - _ ≤ L - _
  linarith only [bound,mul_le_mul_of_nonneg_left mu ht]

/-- Only the labels and the test enter this bound. The auxiliary weights
are existential witnesses produced by the fiber argument. -/
theorem transport_test (S : Ω → Finset I) (hs : Sparse S)
    (tag : Ω → D) (C : Ω → Finset I) (W : Ω → I → ℝ)
    (p : ∀ x i, 0 ≤ W x i)
    (e : ∀ x, (∑ i, W x i) = Real.log (count tag (tag x)))
    (loc : ∀ x i, i ∉ C x → W x i = 0)
    (self : ∀ x, reveal S W x x = 0)
    (joint : ∀ x y, reveal S W x y + reveal S W y x ≤ Real.log (count S (S x ∪ S y)))
    (closed : ∀ x y, 0 < count S (S x ∪ S y))
    (l r : E → Ω) (had : Admissible S C l r) (b : ℝ) (hb : 0 ≤ b)
    (V : Ω → I → ℝ) (d : Ω → ℝ) (Q : Ω → Ω → ℝ)
    (form : ∀ x y, Q x y = d x + d y +
      ∑ i, (V x i * absent S y i + V y i * absent S x i))
    (t : ℝ) (ht : 0 ≤ t) :
    remaining tag Q t ^ 2 ≤ dimension I Q * budget S tag l r b := by
  let L := Real.log (Fintype.card Ω)
  let R (x y) := L - reveal S W x y - reveal S W y x
  have h (x y) : 0 ≤ R x y ∧ R x y ≤ L := by
    have pos (x y) : 0 ≤ reveal S W x y :=
      sum_nonneg fun i _ => mul_nonneg (p x i) (by unfold absent; split <;> norm_num)
    have hl : reveal S W x y + reveal S W y x ≤ L :=
      (joint _ _).trans (Real.log_le_log (Nat.cast_pos.mpr (closed x y))
        (Nat.cast_le.mpr ((card_filter_le _ _).trans card_univ.le)))
    exact ⟨by unfold R; linarith only [hl],
      (sub_le_self _ (pos y x)).trans (sub_le_self _ (pos x y))⟩
  have avg : mean (fun z : Ω × Ω => R z.1 z.2) ≤ info tag := by
    rw [mean_pair R]
    exact tag_average tag S hs W p e
  apply (test_loss tag Q R t ht h avg).trans
  apply (tested_rank L W (absent S) R (fun _ _ => rfl)
    (fun x => by simp [R,self]) V d Q form).trans
  exact mul_le_mul_of_nonneg_left
    (transported_square S hs tag C W p e loc joint closed l r had b hb)
    (tested_dim _ V d Q form)

end
end BlockBound
