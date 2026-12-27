import Adversary
/-! The knots of the deficit curve, their separations, and the
equivalence between ordering all deficits and ordering all lower tails. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

theorem deficit_step (a : ι → ℝ) (htu : t ≤ u) :
    deficit a t ≤ deficit a u :=
  sum_le_sum fun _ _ => max_le_max le_rfl (sub_le_sub_right htu _)

theorem deficit_slope (a : ι → ℝ) (htu : t ≤ u) (hk : (low a u).card ≤ k) :
    deficit a u - deficit a t ≤ (k:ℝ)*(u-t) := by
  rw [deficit_eq a u]
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) (sub_nonneg.mpr htu)
  linarith only [hv,deficit_bound a t (low a u)]

theorem spacing (a : ι → ℝ) (hb : Profile β) (hk : k+1 < Fintype.card ι) :
    ((k:ℝ)+1) * (height a β (k+1) - height a β k) -
      (deficit a (height a β (k+1)) - deficit a (height a β k)) = β k := by
  have hu := height_eq a hb hk
  have hv := height_eq a hb (Nat.lt_of_succ_lt hk)
  rw [quota_succ] at hu
  rw [tail_step a β (Nat.lt_of_succ_lt hk)] at hv
  push_cast at hu
  linarith only [hu,hv]

theorem height_mono (a : ι → ℝ) (hb : Profile β) (hk : k+1 < Fintype.card ι) :
    height a β k ≤ height a β (k+1) := by
  by_contra! ht
  have hu := deficit_slope a ht.le (height_count a hb (Nat.lt_of_succ_lt hk))
  linarith only [spacing a hb hk,hb.nonneg k,hu,ht]

theorem spacing_lower (a : ι → ℝ) (hb : Profile β) (hk : k+1 < Fintype.card ι) :
    β k / ((k:ℝ)+1) ≤ height a β (k+1) - height a β k := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+1)]
  linarith only [spacing a hb hk,deficit_step a (height_mono a hb hk)]

theorem height_order (a : ι → ℝ) (hb : Profile β) (hkn : k ≤ n) (hn : n < Fintype.card ι) :
    height a β k ≤ height a β n := by
  induction n,hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (ih (Nat.lt_of_succ_lt hn)).trans (height_mono a hb hn)

theorem tail_sum (a : ι → ℝ) (β : ℕ → ℝ) (hb : Profile β) (hk : k ≤ Fintype.card ι) :
    tail a β k = ∑ j ∈ range k, height a β j := by
  induction k with
  | zero => simp [tail_zero a hb]
  | succ k ih =>
    rw [sum_range_succ,← ih (Nat.le_of_succ_le hk),tail_step a β hk,sub_add_cancel]

theorem piece_sum (a : ι → ℝ) (hb : Profile β) (t : ℝ) (hk : k ≤ Fintype.card ι) :
    (k:ℝ)*t - tail a β k = ∑ j ∈ range k, (t - height a β j) := by
  rw [tail_sum a β hb hk,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]

theorem pieces_before (a : ι → ℝ) (hb : Profile β) (hk : k ≤ Fintype.card ι)
    (h : ∀ i < k, height a β i ≤ t) {l : ℕ} (hl : l ≤ k) :
    (l:ℝ)*t-tail a β l ≤ (k:ℝ)*t-tail a β k := by
  rw [piece_sum a hb t (hl.trans hk),piece_sum a hb t hk]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun i hi _ =>
    sub_nonneg.mpr (h i (mem_range.mp hi)))

theorem pieces_after (a : ι → ℝ) (β : ℕ → ℝ)
    (h : ∀ i < Fintype.card ι, k ≤ i → t ≤ height a β i)
    {l : ℕ} (hl : k ≤ l) (hle : l ≤ Fintype.card ι) :
    (l:ℝ)*t-tail a β l ≤ (k:ℝ)*t-tail a β k := by
  induction l,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    have hu := ih (Nat.le_of_succ_le hle)
    rw [tail_step a β hle] at hu
    push_cast
    linarith only [hu,h _ hle hkl]

theorem exposed (a : ι → ℝ) (hb : Profile β) (hk : k ≤ Fintype.card ι)
    (hlo : ∀ i < k, height a β i ≤ t)
    (hhi : ∀ i < Fintype.card ι, k ≤ i → t ≤ height a β i) :
    envelope a β t = (k:ℝ)*t - tail a β k := by
  obtain ⟨l,hl,he⟩ := envelope_attained a β t
  refine le_antisymm ?_ (envelope_piece a β t hk)
  rw [he]
  rcases le_total l k with h|h
  · exact pieces_before a hb hk hlo h
  · exact pieces_after a β hhi h hl

theorem expose_tail (a : ι → ℝ) (hb : Profile β) (hk : k ≤ Fintype.card ι) :
    ∃ t, envelope a β t = (k:ℝ)*t - tail a β k := by
  rcases hk.eq_or_lt with e | h
  · cases k with
    | zero => exact ⟨0,exposed a hb hk (by intros;omega) (by intros;omega)⟩
    | succ k =>
      exact ⟨height a β k,exposed a hb hk
        (fun i hi => height_order a hb (Nat.le_of_lt_succ hi) hk) (by intros;omega)⟩
  · exact ⟨height a β k,exposed a hb hk (fun i hi => height_order a hb hi.le h)
      (fun i hi hil => height_order a hb hil hi)⟩

theorem envelope_order (hg : Profile γ) :
    (∀ t, envelope a β t ≤ envelope x γ t) ↔
      ∀ k ≤ Fintype.card ι, tail x γ k ≤ tail a β k := by
  constructor
  · intro h k hk
    obtain ⟨t,he⟩ := expose_tail x hg hk
    linarith only [h t,he,envelope_piece a β t hk]
  · intro h t
    obtain ⟨k,hk,he⟩ := envelope_attained a β t
    rw [he]
    exact (sub_le_sub_left (h k hk) _).trans (envelope_piece x γ t hk)

end Reserve
