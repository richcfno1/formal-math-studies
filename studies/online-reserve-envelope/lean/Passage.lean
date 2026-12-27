import Recovery
/-! Exact propagation of a reserve comparison down the tail recursion.
The two nonnegative terms distinguish inherited and newly created gaps. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def width (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) :=
  (k:ℝ) - (low a (height a β k)).card

def excess (a x : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) :=
  let I := low a (height a β k)
  deficit x (height x β k) - ((I.card:ℝ)*height x β k - amt a I)

theorem width_nonneg (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    0 ≤ width a β k :=
  sub_nonneg.mpr (Nat.cast_le.mpr (height_count a hb hk))

theorem excess_nonneg (hd : deficit a (height x β k) ≤ deficit x (height x β k)) :
    0 ≤ excess a x β k :=
  sub_nonneg.mpr ((deficit_bound a _ _).trans hd)

theorem propagation (a x : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    (width a β k + 1) * (tail a β k - tail x β k) =
      width a β k * (tail a β (k+1) - tail x β (k+1)) + excess a x β k := by
  have hu := height_eq a hb hk
  have hv := height_eq x hb hk
  rw [deficit_eq] at hu
  have ha : tail a β (k+1) = tail a β k + height a β k := by
    linarith only [tail_step a β hk]
  have hx : tail x β (k+1) = tail x β k + height x β k := by
    linarith only [tail_step x β hk]
  rw [ha,hx]
  unfold width excess
  dsimp
  linarith only [hu,hv]

theorem passage (hb : Profile β) (hk : k < Fintype.card ι)
    (ht : tail x β (k+1) ≤ tail a β (k+1))
    (hd : deficit a (height x β k) ≤ deficit x (height x β k)) :
    tail x β k ≤ tail a β k := by
  have hw := width_nonneg a hb hk
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (add_pos_of_nonneg_of_pos hw zero_lt_one)
  rw [propagation a x hb hk]
  exact add_nonneg (mul_nonneg hw (sub_nonneg.mpr ht)) (excess_nonneg hd)

theorem compare_tails (hb : Profile β) (ht : total x ≤ total a)
    (hd : ∀ k < Fintype.card ι, deficit a (height x β k) ≤ deficit x (height x β k))
    (hk : k ≤ Fintype.card ι) : tail x β k ≤ tail a β k := by
  induction hk using Nat.decreasingInduction with
  | self => rw [tail_top,tail_top]; exact sub_le_sub_right ht _
  | of_succ k hk ih => exact passage hb hk ih (hd _ hk)

theorem equal_tail_iff (hb : Profile β) (hk : k < Fintype.card ι)
    (ht : tail x β (k+1) ≤ tail a β (k+1))
    (hd : deficit a (height x β k) ≤ deficit x (height x β k)) :
    tail a β k = tail x β k ↔
      (width a β k = 0 ∨ tail a β (k+1) = tail x β (k+1)) ∧ excess a x β k = 0 := by
  have hw := width_nonneg a hb hk
  have hp := add_pos_of_nonneg_of_pos hw zero_lt_one
  rw [← sub_eq_zero,← mul_eq_zero_iff_left hp.ne',propagation a x hb hk,
    add_eq_zero_iff_of_nonneg (mul_nonneg hw (sub_nonneg.mpr ht)) (excess_nonneg hd),
    mul_eq_zero,sub_eq_zero]

theorem dominance (hb : Profile β) (ht : total x ≤ total a)
    (hd : ∀ t, deficit a t ≤ deficit x t) (t : ℝ) :
    envelope a β t ≤ envelope x β t :=
  (envelope_order hb).mpr (fun _ h => compare_tails hb ht (fun _ _ => hd _) h) t

theorem same_deficits_iff (hb : Profile β) (ht : total x = total a)
    (hd : ∀ t, deficit a t ≤ deficit x t) :
    (∀ t, envelope a β t = envelope x β t) ↔
      ∀ k < Fintype.card ι, deficit a (height a β k) = deficit x (height a β k) := by
  constructor
  · intro h k hk
    exact ((identify_reserves hb).mp h |>.2 k hk).2
  · intro h t
    exact le_antisymm (dominance hb ht.le hd t)
      ((envelope_order hb).mpr
        (fun _ hk => compare_tails hb ht.ge (fun j hj => (h j hj).ge) hk) t)

end Reserve
