import Levels
/-! The offline quota is the sum of the k largest allowed loads.
The exact worst lower-tail sums of residuals are computed in reverse. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

structure Profile (β : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ β k
  decreasing : Antitone β

def quota (β : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range k, β j

theorem quota_succ (β : ℕ → ℝ) (k : ℕ) : quota β (k+1) = quota β k + β k :=
  sum_range_succ β k

def total (a : ι → ℝ) := amt a univ

def tail (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < Fintype.card ι then
    tail a β (k+1) - level a k (tail a β (k+1) + quota β k)
  else total a - quota β (Fintype.card ι)
termination_by Fintype.card ι - k

def height (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) :=
  level a k (tail a β (k+1) + quota β k)

theorem tail_top (a : ι → ℝ) (β : ℕ → ℝ) :
    tail a β (Fintype.card ι) = total a - quota β (Fintype.card ι) := by
  rw [tail,ite_eq_right (lt_irrefl _)]

theorem tail_step (a : ι → ℝ) (β : ℕ → ℝ) (hk : k < Fintype.card ι) :
    tail a β k = tail a β (k+1) - height a β k := by
  rw [tail,ite_eq_left hk]
  rfl

theorem tail_under (a : ι → ℝ) (hb : Profile β) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Under a k (tail a β k + quota β k) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    intro S hs
    rw [tail_top,sub_add_cancel,eq_univ_of_card S hs]
    exact le_rfl
  | of_succ k hk ih =>
    have h := level_eq (a := a) (k := k) (w := tail a β (k+1)+quota β k) (by
      intro S hs
      have ht := ih S hs
      rw [quota_succ] at ht
      linarith only [ht,hb.nonneg k])
    intro S hs
    have hv := deficit_bound a (height a β k) S
    rw [hs] at hv
    rw [tail_step a β hk]
    unfold height at *
    linarith only [h,hv]

theorem post_under (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    Under a (k+1) (tail a β (k+1) + quota β k) := by
  intro S hs
  have hu := tail_under a hb hk S hs
  rw [quota_succ] at hu
  linarith only [hu,hb.nonneg k]

theorem height_eq (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    (k:ℝ) * height a β k - deficit a (height a β k) = tail a β k + quota β k := by
  rw [tail_step a β hk]
  unfold height
  linarith only [level_eq (post_under a hb hk)]

theorem height_count (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    (low a (height a β k)).card ≤ k := low_count (post_under a hb hk)

theorem tail_zero (a : ι → ℝ) (hb : Profile β) : tail a β 0 = 0 := by
  by_cases h : 0 < Fintype.card ι
  · have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero (height_count a hb h))
    have he := height_eq a hb h
    simpa [deficit_eq a (height a β 0),hz,amt,quota] using he.symm
  · have h0 := Nat.eq_zero_of_not_pos h
    have he := tail_top a β
    have hz : (univ : Finset ι) = ∅ := card_eq_zero.mp (by simp [h0])
    rw [h0] at he
    simpa [total,amt,hz,quota] using he

/-- At every stage the tail is the lower envelope of affine functions. -/
theorem cut_bound (a : ι → ℝ) (β : ℕ → ℝ) (hk : k < Fintype.card ι)
    (hs : S.card ≤ k) :
    ((k:ℝ)+1-S.card) * tail a β k ≤
      ((k:ℝ)-S.card) * tail a β (k+1) + amt a S - quota β k := by
  rw [tail_step a β hk]
  unfold height
  linarith only [level_bound a (tail a β (k+1) + quota β k) hs]

theorem cut_tight (a : ι → ℝ) (β : ℕ → ℝ) (hk : k < Fintype.card ι) :
    ∃ S : Finset ι, S.card ≤ k ∧
      ((k:ℝ)+1-S.card) * tail a β k =
      ((k:ℝ)-S.card) * tail a β (k+1) + amt a S - quota β k := by
  obtain ⟨S,hs,he⟩ := supporting_cut a k (tail a β (k+1)+quota β k)
  refine ⟨S,hs,?_⟩
  rw [tail_step a β hk]
  unfold height
  linarith only [he]

theorem smaller_height (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι)
    (hu : u ≤ height a β k) :
    (k:ℝ) * u - deficit a u ≤ tail a β k + quota β k := by
  rw [← height_eq a hb hk,deficit_eq a (height a β k)]
  have hle : (↑(low a (height a β k)).card:ℝ) ≤ k := Nat.cast_le.mpr (height_count a hb hk)
  linarith only [deficit_bound a u (low a (height a β k)),
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hu)]

end Reserve
