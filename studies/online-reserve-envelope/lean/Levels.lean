import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Residual vectors are signed. The deficit curve represents all
lower-tail sums. A finite affine maximum determines each cut level. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def amt (a : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, a i

def low (a : ι → ℝ) (t : ℝ) := univ.filter (fun i => a i < t)

def deficit (a : ι → ℝ) (t : ℝ) := ∑ i, max 0 (t - a i)

theorem mem_low : i ∈ low a t ↔ a i < t := by simp [low]

omit [Fintype ι] in
theorem amt_insert (a : ι → ℝ) (hi : i ∉ S) : amt a (insert i S) = a i + amt a S :=
  sum_insert hi

omit [Fintype ι] in
theorem amt_erase (a : ι → ℝ) (hi : i ∈ S) : amt a S = a i + amt a (S.erase i) :=
  (add_sum_erase S a hi).symm

theorem deficit_bound (a : ι → ℝ) (t : ℝ) (S : Finset ι) :
    (S.card:ℝ) * t - amt a S ≤ deficit a t := by
  rw [amt,← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact (sum_le_sum (fun i _ => le_max_right 0 (t - a i))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => le_max_left _ _))

theorem deficit_at (hi : ∀ i ∈ S, a i ≤ t) (ho : ∀ i ∉ S, t ≤ a i) :
    deficit a t = (S.card:ℝ)*t - amt a S := by
  rw [amt,← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  unfold deficit
  rw [← sum_subset (subset_univ S) (fun i _ h => max_eq_left (sub_nonpos.mpr (ho i h)))]
  exact sum_congr rfl fun i h => max_eq_right (sub_nonneg.mpr (hi i h))

theorem deficit_eq (a : ι → ℝ) (t : ℝ) :
    deficit a t = ((low a t).card:ℝ)*t - amt a (low a t) :=
  deficit_at (fun _ h => (mem_low.mp h).le) (fun _ h => not_lt.mp (mt mem_low.mpr h))

theorem deficit_mono (h : ∀ i, x i ≤ y i) (t : ℝ) : deficit y t ≤ deficit x t :=
  sum_le_sum fun i _ => max_le_max le_rfl (sub_le_sub_left (h i) t)

/-- For a post-request total w, this is the candidate cut level when S
is the set of machines too low to be reached. k+1 machines remain. -/
def candidate (a : ι → ℝ) (k : ℕ) (w : ℝ) (S : Finset ι) :=
  (w - amt a S) / ((k:ℝ)+1-S.card)

def cuts (ι : Type*) [Fintype ι] (k : ℕ) := univ.filter (fun S : Finset ι => S.card ≤ k)

theorem mem_cuts : S ∈ cuts ι k ↔ S.card ≤ k := by simp [cuts]

theorem cuts_nonempty (ι : Type*) [Fintype ι] (k : ℕ) : (cuts ι k).Nonempty :=
  ⟨∅,mem_cuts.mpr (by simp)⟩

def level (a : ι → ℝ) (k : ℕ) (w : ℝ) :=
  (cuts ι k).sup' (cuts_nonempty ι k) (candidate a k w)

theorem level_witness (a : ι → ℝ) (k : ℕ) (w : ℝ) :
    ∃ S : Finset ι, S.card ≤ k ∧ level a k w = candidate a k w S := by
  obtain ⟨S,h,e⟩ := exists_mem_eq_sup' (cuts_nonempty ι k) (candidate a k w)
  exact ⟨S,mem_cuts.mp h,e⟩

omit [Fintype ι] in
theorem denominator (hs : S.card ≤ k) : 0 < (k:ℝ)+1-S.card :=
  sub_pos.mpr (by exact_mod_cast (show S.card < k+1 by omega))

theorem level_bound (a : ι → ℝ) (w : ℝ) (hs : S.card ≤ k) :
    w ≤ ((k:ℝ)+1-S.card)*level a k w + amt a S := by
  have h : candidate a k w S ≤ level a k w :=
    le_sup' (candidate a k w) (mem_cuts.mpr hs)
  rw [candidate, div_le_iff₀ (denominator hs)] at h
  linarith only [h]

theorem supporting_cut (a : ι → ℝ) (k : ℕ) (w : ℝ) :
    ∃ S : Finset ι, S.card ≤ k ∧
      w = ((k:ℝ)+1-S.card)*level a k w + amt a S := by
  obtain ⟨S,hs,he⟩ := level_witness a k w
  rw [candidate,eq_div_iff (denominator hs).ne'] at he
  exact ⟨S,hs,by linarith only [he]⟩

def Under (a : ι → ℝ) (k : ℕ) (w : ℝ) := ∀ S : Finset ι, S.card = k → w ≤ amt a S

theorem level_support (hu : Under a (k+1) w) :
    ∃ S : Finset ι, S.card ≤ k ∧ (∀ i ∈ S, a i ≤ level a k w) ∧
      (∀ i ∉ S, level a k w ≤ a i) ∧
      w = ((k:ℝ)+1-S.card)*level a k w + amt a S := by
  obtain ⟨S,hs,he⟩ := supporting_cut a k w
  refine ⟨S,hs,?_,?_,he⟩
  · intro i hi
    have h := level_bound a w ((card_erase_le (a := i) (s := S)).trans hs)
    have hc := card_erase_add_one hi
    have ht : ((S.erase i).card:ℝ) + 1 = S.card := by exact_mod_cast hc
    rw [amt_erase a hi] at he
    rw [← ht] at he
    linarith only [h,he]
  · intro i hi
    rcases hs.eq_or_lt with h | h
    · have hv := hu (insert i S) (by rw [card_insert_of_notMem hi,h])
      rw [amt_insert a hi] at hv
      rw [h] at he
      linarith only [hv,he]
    · have hv := level_bound a w (show (insert i S).card ≤ k by
        rw [card_insert_of_notMem hi]; omega)
      rw [amt_insert a hi,card_insert_of_notMem hi] at hv
      push_cast at hv
      linarith only [hv,he]

theorem level_eq (hu : Under a (k+1) w) :
    (k+1:ℝ)*level a k w - deficit a (level a k w) = w := by
  obtain ⟨_,_,h₁,h₂,he⟩ := level_support hu
  rw [deficit_at h₁ h₂]
  linarith only [he]

theorem low_count (hu : Under a (k+1) w) : (low a (level a k w)).card ≤ k := by
  obtain ⟨S,hs,_,ho,_⟩ := level_support hu
  exact (card_le_card (show low a (level a k w) ⊆ S from fun i hi =>
    by_contra fun hn => (mem_low.mp hi).not_ge (ho i hn))).trans hs

end Reserve
