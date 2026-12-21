import SecondMoment
import LabelEntropy
import FamilyBlocks
import Consequences
import SharpBits

namespace BlockBound
open Finset

variable {Ω I A α : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq α]

/-- The operation only has to preserve a block when the other label misses it. -/
theorem label_bound (S : Ω → Finset I) (hs : Sparse S)
    (f : Ω → I → A) (inj : Function.Injective f)
    (op : Ω → Ω → Ω) (join : ∀ x y, S (op x y) = S x ∪ S y)
    (left : ∀ x y i, i ∉ S y → f (op x y) i = f x i)
    (right : ∀ x y i, i ∉ S x → f (op x y) i = f y i) :
    let L := Real.log (Fintype.card Ω)
    L ^ 2 ≤ ((Fintype.card I : ℝ)+1) *
      ((L + Fintype.card I * Real.log 2) * info S -
        L * (info (joinLabels S) - Real.log 2)) := by
  obtain ⟨W, p, e, diag, pair⟩ := reveals S f inj op join left right
  apply weight_bound S hs W p e diag pair
  intro x y
  rw [← join x y]
  exact support_count_pos S _

omit [Nonempty Ω] [Fintype I] in
theorem label_positive (S : Ω → Finset I) : 0 ≤ info S := by
  apply mean_nonnegative
  intro x
  apply sub_nonneg.mpr
  apply Real.log_le_log (info_count_pos S x)
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans card_univ.le)

variable {F : Finset (Finset α)}

/-- Joint size and entropy bound on the block supports of a uniform row
and of the union of two independent uniform rows. -/
theorem block_entropy (uc : UC F) (ne : F.Nonempty) (g : α → I)
    (hs : Sparse (touches g F)) :
    let S := touches g F
    let L := Real.log F.card
    L ^ 2 ≤ ((Fintype.card I : ℝ)+1) *
      ((L + Fintype.card I * Real.log 2) * info S -
        L * (info (joinLabels S) - Real.log 2)) := by
  let _ : Nonempty (↥F) := ne.to_subtype
  obtain ⟨f,op,inj,join,left,right⟩ := block_data uc g
  simpa only [Fintype.card_coe] using label_bound _ hs f inj op join left right

theorem block_param (uc : UC F) (ne : F.Nonempty) (g : α → I)
    (hs : Sparse (touches g F)) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hu : (1-a) * info (touches g F) ≤ info (joinLabels (touches g F))) :
    let k := (Fintype.card I : ℝ)
    Real.log F.card ≤ (a*k*(k+1)+(k+1)+k/a)*Real.log 2 := by
  let _ : Nonempty (↥F) := ne.to_subtype
  exact quadratic_param ha ha' (label_positive _) (label_upper _) hu
    (block_entropy uc ne g hs)

theorem block_coarse (uc : UC F) (ne : F.Nonempty) (g : α → I)
    (hs : Sparse (touches g F)) :
    let k := (Fintype.card I : ℝ)
    Real.log F.card ≤ (k*(k+1)/2+3*k+1)*Real.log 2 := by
  let _ : Nonempty (↥F) := ne.to_subtype
  exact quadratic_half (label_positive _) (label_upper _) (label_lower _ hs)
    (block_entropy uc ne g hs)

/-- Retain the exact entropy deficit of a fair bit. -/
theorem block_quadratic (uc : UC F) (ne : F.Nonempty) (g : α → I)
    (hs : Sparse (touches g F)) :
    let k := (Fintype.card I : ℝ)
    let L := Real.log F.card
    L ^ 2 ≤ (k+1) * ((k * Real.log 2)^2 + L*(k*beta+Real.log 2)) := by
  let _ : Nonempty (↥F) := ne.to_subtype
  have hl : 0 ≤ Real.log F.card := Real.log_nonneg (Nat.one_le_cast.mpr (card_pos.mpr ne))
  exact add_loss (Nat.cast_nonneg _) hl (label_upper _) (union_loss _ hs)
    (block_entropy uc ne g hs)

theorem block_size (uc : UC F) (ne : F.Nonempty) (g : α → I)
    (hs : Sparse (touches g F)) :
    let k := (Fintype.card I : ℝ)
    Real.log F.card ≤ (77/408*k*(k+1)+63/10*k+1)*Real.log 2 :=
  add_loss_numeric (Nat.cast_nonneg _) (block_quadratic uc ne g hs)

variable [Fintype α]

theorem maximal_size (uc : UC F) (ne : F.Nonempty)
    (half : ∀ x : α, 2 * (F.filter fun b => x ∈ b).card ≤ F.card) :
    let k := ((maximal F).card : ℝ)
    Real.log F.card ≤ (77/408*k*(k+1)+63/10*k+1)*Real.log 2 := by
  obtain ⟨g, hs⟩ := sparse_blocks half
  simpa only [Fintype.card_coe] using block_size uc ne g hs

theorem strict_majority (uc : UC F) (ne : F.Nonempty)
    (big : let k := ((maximal F).card : ℝ)
           (77/408*k*(k+1)+63/10*k+1)*Real.log 2 < Real.log F.card) :
    ∃ x : α, F.card < 2 * (F.filter fun b => x ∈ b).card := by
  by_contra! half
  exact (not_lt_of_ge (maximal_size uc ne half)) big

end BlockBound
