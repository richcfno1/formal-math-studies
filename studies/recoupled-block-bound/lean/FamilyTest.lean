import PairTest
import FamilyBlocks

/-! # Bounds for a tagged partition of an actual family -/

namespace BlockBound
open Finset
noncomputable section
variable {α I E D : Type} [DecidableEq α] [Fintype I] [DecidableEq I]
  [Fintype E] [Nonempty E] [DecidableEq D]

theorem family_test {F : Finset (Finset α)} [Nonempty ↥F] (uc : UC F)
    (g : α → I) (hs : Sparse (touches g F))
    (tag : ↥F → D) (C : ↥F → Finset I)
    (refineS : ∀ x y, tag x = tag y → touches g F x = touches g F y)
    (vary : ∀ x y i, tag x = tag y → i ∉ C x → contents g F x i = contents g F y i)
    (l r : E → ↥F) (had : Admissible (touches g F) C l r) (b : ℝ) (hb : 0 ≤ b)
    (V : ↥F → I → ℝ) (d : ↥F → ℝ) (Q : ↥F → ↥F → ℝ)
    (form : ∀ x y, Q x y = d x + d y + ∑ i, (V x i * absent (touches g F) y i +
      V y i * absent (touches g F) x i))
    (t : ℝ) (ht : 0 ≤ t) :
    remaining tag Q t ^ 2 ≤ dimension I Q * budget (touches g F) tag l r b := by
  obtain ⟨op,inj,j,hl,hr⟩ := block_data uc g
  obtain ⟨W,p,e,loc,self,joint⟩ :=
    tagged_reveals _ tag C _ inj op j hl hr refineS vary
  have closed (x y) : 0 < count (touches g F) (touches g F x ∪ touches g F y) := by
    rw [← j]
    exact support_count_pos _ _
  exact transport_test _ hs tag C W p e loc self joint closed l r had b hb V d Q form t ht

theorem family_bound {F : Finset (Finset α)} [Nonempty ↥F] (uc : UC F)
    (g : α → I) (hs : Sparse (touches g F))
    (tag : ↥F → D) (C : ↥F → Finset I)
    (refineS : ∀ x y, tag x = tag y → touches g F x = touches g F y)
    (vary : ∀ x y i, tag x = tag y → i ∉ C x → contents g F x i = contents g F y i)
    (l r : E → ↥F) (had : Admissible (touches g F) C l r) (b : ℝ) (hb : 0 ≤ b) :
    (Real.log F.card)^2 ≤ ((Fintype.card I : ℝ) + 1) * budget (touches g F) tag l r b := by
  have h := family_test uc g hs tag C refineS vary l r had b hb
    (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) (by intros; simp) 0 le_rfl
  have hL : 0 ≤ Real.log (Fintype.card ↥F) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  simp only [remaining,dimension,zero_mul,sub_zero,max_self,mean_const,mul_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,max_eq_right hL] at h
  simpa only [Fintype.card_coe] using h

end
end BlockBound
