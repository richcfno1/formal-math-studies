import Peaks

/-! An exact identity for the suboptimality of any packing after
edge deletions. Only unused capacity off the largest fibers is charged. -/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {p : D → V} {a : D → V → ℝ}

def shortfall (H : Finset (D → V)) (p : D → V) : ℝ :=
  H.card / (total H p-H.card)

def value (q : ℕ) (H : Finset (D → V)) (p : D → V) : ℝ :=
  q-shortfall H p

def Abundant (H : Finset (D → V)) (p : D → V) : Prop :=
  (H.card:ℝ)^2 ≤ total H p

def penalty (F H : Finset (D → V)) (p : D → V) (a : D → V → ℝ) : ℝ :=
  ∑ i, ∑ v ∈ side F i, (top H p i-deg H i v)*a i v

def Concentrated (F H : Finset (D → V)) (p : D → V) (a : D → V → ℝ) : Prop :=
  ∀ i v, v ∈ side F i → deg H i v < top H p i → a i v = 0

theorem denominator (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    0 < total H p - H.card := by linarith [total_lower hf hs hn hk,order_pos hf]

theorem ratio (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    0 < shortfall H p ∧ total H p * shortfall H p = H.card*(1+shortfall H p) := by
  have hu := denominator hf hs hn hk
  have ht : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr hn
  refine ⟨div_pos ht hu,?_⟩
  unfold shortfall
  linarith [mul_div_cancel₀ (H.card:ℝ) hu.ne']

theorem reserve (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (ha : Abundant H p) : H.card * shortfall H p ≤ 1 + shortfall H p := by
  obtain ⟨hp,he⟩ := ratio hf hs hn hk
  have ht : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr hn
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [he,mul_le_mul_of_nonneg_right ha hp.le]

theorem abundant_small (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p)
    (hh : H.card^2 ≤ q+H.card) : Abundant H p := by
  refine le_trans ?_ (total_lower hf hs hn hk)
  exact_mod_cast (show H.card^2 ≤ H.card+q by omega)

theorem summed_scores (hs : H ⊆ F) (a : D → V → ℝ) :
    ∑ i, ∑ v ∈ side F i, deg H i v * a i v = ∑ x ∈ H, score a x := by
  rw [← pair_sum]
  refine sum_congr rfl fun i _ => (sum_subset (side_mono hs i) ?_).symm
  intro v _ hv
  rw [outside_zero hv,zero_mul]

theorem penalty_identity (hp : Plane q F) (hs : H ⊆ F) (hn : H.Nonempty)
    (hk : Peaks H p) (hw : Hollow F H w) :
    penalty F H p (slack F w) =
      (total H p-H.card)*(value q H p-∑ x ∈ F, w x) := by
  have hm := margin_load hp hw.1
  have he := (ratio hp.1 hs hn hk).2
  unfold penalty
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hm.2]
  rw [← sum_mul,summed_scores hs,sum_congr rfl (hollow_scores hp hs hw),
    sum_const,nsmul_eq_mul]
  unfold value total at *
  linarith

theorem penalty_nonneg (hk : Peaks H p) (ha : Margin F a d) : 0 ≤ penalty F H p a :=
  sum_nonneg fun i _ => sum_nonneg fun _ hv =>
    mul_nonneg (sub_nonneg.mpr ((hk i).2 _)) (ha.1 _ _ hv)

theorem penalty_zero (hk : Peaks H p) (ha : Margin F a d) :
    penalty F H p a = 0 ↔ Concentrated F H p a := by
  have h (i : D) (v) (hv : v ∈ side F i) : 0 ≤ (top H p i-deg H i v)*a i v :=
    mul_nonneg (sub_nonneg.mpr ((hk i).2 _)) (ha.1 _ _ hv)
  constructor
  · intro hz i v hv ht
    have h₁ := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => sum_nonneg (h j))).mp hz i (mem_univ _)
    have h₂ := (sum_eq_zero_iff_of_nonneg (h i)).mp h₁ v hv
    exact (mul_eq_zero.mp h₂).resolve_left (sub_pos.mpr ht).ne'
  · intro hc
    refine sum_eq_zero fun i _ => sum_eq_zero fun v hv => ?_
    rcases ((hk i).2 v).eq_or_lt with he|he
    · rw [he,top,sub_self,zero_mul]
    · rw [hc i v hv he,mul_zero]

theorem deletion_bound (hp : Plane q F) (hs : H ⊆ F) (hn : H.Nonempty)
    (hk : Peaks H p) (hw : Packing (F \ H) w) :
    ∑ x ∈ F \ H, w x ≤ value q H p := by
  have h := pad_hollow hw
  have he := penalty_identity hp hs hn hk h
  have hz := penalty_nonneg hk (margin_load hp h.1)
  rw [he,erase_total] at hz
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz (denominator hp.1 hs hn hk))

theorem optimal_iff (hp : Plane q F) (hs : H ⊆ F) (hn : H.Nonempty)
    (hk : Peaks H p) (hw : Packing (F \ H) w) :
    ∑ x ∈ F \ H, w x = value q H p ↔ Concentrated F H p (slack F (pad H w)) := by
  have h := pad_hollow hw
  rw [← penalty_zero hk (margin_load hp h.1),penalty_identity hp hs hn hk h,erase_total,
    mul_eq_zero,or_iff_right (denominator hp.1 hs hn hk).ne',sub_eq_zero,eq_comm]

theorem low_weight (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    q - H.card/(q:ℝ) ≤ value q H p := by
  have hq := order_pos hf
  have hk' := total_lower hf hs hn hk
  unfold value shortfall
  exact sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq (by linarith)) _

theorem high_weight (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    value q H p ≤ q-H.card/(q+1+(H.card:ℝ)*(H.card-1)/2-H.card) := by
  unfold value shortfall
  exact sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (denominator hf hs hn hk) (by linarith [total_upper hf hs hk])) _

theorem low_weight_iff (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    value q H p = q-H.card/(q:ℝ) ↔ Flat H := by
  have ht : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr hn
  rw [← total_flat hf hs hn hk,value,shortfall,sub_right_inj,
    div_eq_div_iff (denominator hf hs hn hk).ne' (order_pos hf).ne',
    mul_right_inj' ht.ne']
  constructor <;> intro h <;> linarith

theorem high_weight_iff (hf : Family q F) (hs : H ⊆ F) (hn : H.Nonempty) (hk : Peaks H p) :
    value q H p = q-H.card/(q+1+(H.card:ℝ)*(H.card-1)/2-H.card) ↔ Sparse H := by
  have ht : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr hn
  have hden := denominator hf hs hn hk
  have hu := total_upper hf hs hk
  rw [← total_sparse hf hs hk,value,shortfall,sub_right_inj,
    div_eq_div_iff hden.ne' (show q+1+(H.card:ℝ)*(H.card-1)/2-H.card ≠ 0 by linarith),
    mul_right_inj' ht.ne']
  constructor <;> intro h <;> linarith

end
end PlanePack
