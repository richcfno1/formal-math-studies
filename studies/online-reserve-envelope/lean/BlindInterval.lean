import Checks
/-! A sharp non-identification phenomenon. Even knowing the worst single
machine for every positive intensity fails to recover a spread parameter. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def flat (c : ℝ) (_ : ℕ) := c

theorem flat_profile (hc : 0 ≤ t) : Profile (flat t) :=
  ⟨fun _ => hc,fun _ _ _ => le_rfl⟩

theorem flat_quota (t : ℝ) (k : ℕ) : quota (flat t) k = k * t := by
  simp [flat,quota]

theorem three_card : Fintype.card (Option Bool) = 3 := by simp

theorem triple_sum (t : ℝ) : total (triple t) = 20 := by
  simp only [total,amt,Fintype.sum_option,Fintype.sum_bool,triple]
  ring

theorem triple_nonneg (ht : 0 ≤ t) (hu : t ≤ 10) (S : Finset (Option Bool)) :
    0 ≤ amt (triple t) S := by
  refine sum_nonneg fun i _ => ?_
  cases i with
  | none => exact le_rfl
  | some i =>
    cases i <;> rw [triple] <;> linarith

theorem triple_pair (ht : 0 ≤ t) (hu : t ≤ 10) {S : Finset (Option Bool)}
    (hs : S.card = 2) : 10-t ≤ amt (triple t) S := by
  have h := deficit_bound (triple t) (10-t) S
  have he : deficit (triple t) (10-t) = 10-t := by
    simp only [deficit,Fintype.sum_option,Fintype.sum_bool,triple,sub_zero,sub_self,max_self,
      max_eq_right (sub_nonneg.mpr hu),max_eq_left (show 10-t-(10+t) ≤ 0 by linarith)]
    ring
  rw [hs,he] at h
  push_cast at h
  linarith only [h]

theorem triple_top (s c : ℝ) : tail (triple s) (flat c) 3 = 20 - 3*c := by
  have h := tail_top (triple s) (flat c)
  rw [three_card,triple_sum,flat_quota] at h
  norm_num at h
  exact h

theorem second_formula (ht : 0 ≤ t) (hu : t ≤ 10) (c : ℝ) :
    tail (triple t) (flat c) 2 = min ((40-8*c)/3) (min ((20-5*c)/2) (10-t-2*c)) := by
  have hk : 2 < Fintype.card (Option Bool) := by rw [three_card];decide
  apply le_antisymm
  · have h₀ := cut_bound (triple t) (flat c) hk
      (show (∅ : Finset (Option Bool)).card ≤ 2 by simp)
    have h₁ := cut_bound (triple t) (flat c) hk
      (show ({none} : Finset (Option Bool)).card ≤ 2 by simp)
    have h₂ := cut_bound (triple t) (flat c) hk
      (show ({none,some false} : Finset (Option Bool)).card ≤ 2 by simp)
    norm_num [flat_quota,triple_top,amt,triple] at h₀ h₁ h₂
    exact le_min (by linarith only [h₀])
      (le_min (by linarith only [h₁]) (by linarith only [h₂]))
  · obtain ⟨S,hs,he⟩ := cut_tight (triple t) (flat c) hk
    rw [flat_quota,triple_top] at he
    rcases show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega with h|h|h
    · apply min_le_of_left_le
      rw [h] at he
      push_cast at he
      linarith only [he,triple_nonneg ht hu S]
    · apply min_le_of_right_le
      apply min_le_of_left_le
      rw [h] at he
      push_cast at he
      linarith only [he,triple_nonneg ht hu S]
    · apply min_le_of_right_le
      apply min_le_of_right_le
      rw [h] at he
      push_cast at he
      linarith only [he,triple_pair ht hu h]

theorem first_formula (ht : 0 ≤ t) (hu : t ≤ 10) (c : ℝ) :
    tail (triple t) (flat c) 1 = min (-c) ((tail (triple t) (flat c) 2 - c)/2) := by
  have hk : 1 < Fintype.card (Option Bool) := by rw [three_card];decide
  apply le_antisymm
  · have h₀ := cut_bound (triple t) (flat c) hk
      (show (∅ : Finset (Option Bool)).card ≤ 1 by simp)
    have h₁ := cut_bound (triple t) (flat c) hk
      (show ({none} : Finset (Option Bool)).card ≤ 1 by simp)
    norm_num [flat_quota,amt,triple] at h₀ h₁
    exact le_min (by linarith only [h₁]) (by linarith only [h₀])
  · obtain ⟨S,hs,he⟩ := cut_tight (triple t) (flat c) hk
    rw [flat_quota] at he
    rcases show S.card = 0 ∨ S.card = 1 by omega with h|h
    · apply min_le_of_right_le
      rw [h] at he
      push_cast at he
      linarith only [he,triple_nonneg ht hu S]
    · apply min_le_of_left_le
      rw [h] at he
      push_cast at he
      linarith only [he,triple_nonneg ht hu S]

def baseline (c : ℝ) := min (-c) (min ((40-11*c)/6) ((20-7*c)/4))

theorem four_pieces (ht : 0 ≤ t) (hu : t ≤ 10) (c : ℝ) :
    tail (triple t) (flat c) 1 = min (baseline c) ((10-t-3*c)/2) := by
  rw [first_formula ht hu,second_formula ht hu,baseline]
  have h (x y : ℝ) : (min x y - c)/2 = min ((x-c)/2) ((y-c)/2) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)]
    · rw [min_eq_right h,min_eq_right (by linarith)]
  rw [h,h,← min_assoc,← min_assoc,min_assoc (-c) (((40-8*c)/3-c)/2)]
  ring_nf

theorem flat_trace (ht : 0 ≤ t) (hu : t ≤ 10/3) (c : ℝ) :
    tail (triple t) (flat c) 1 = baseline c := by
  rw [four_pieces ht (by linarith)]
  apply min_eq_left
  rcases le_total c (20/3) with h|h
  · exact (min_le_left _ _).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)

theorem separating_intensity (ht : 0 ≤ t) (hu : t ≤ 10) :
    tail (triple t) (flat (20/3)) 1 = (-10 - max t (10/3)) / 2 := by
  rw [four_pieces ht hu]
  have hb : baseline (20/3) = -20/3 := by norm_num [baseline]
  rw [hb]
  rcases le_total t (10/3) with h|h
  · rw [max_eq_right h,min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h,min_eq_right (by linarith)]
    ring

theorem blind_interval (ht : 0 ≤ t) (ht' : t ≤ 10) (hu : 0 ≤ u) (hu' : u ≤ 10) :
    (∀ c > 0, tail (triple t) (flat c) 1 = tail (triple u) (flat c) 1) ↔
      max t (10/3) = max u (10/3) := by
  constructor
  · intro h
    have he := h (20/3) (by norm_num)
    rw [separating_intensity ht ht',separating_intensity hu hu'] at he
    linarith only [he]
  · intro h c _
    by_cases e : t = u
    · rw [e]
    have ht₀ : t ≤ 10/3 := by
      by_contra! h'
      rw [max_eq_left h'.le] at h
      rcases max_choice u (10/3) with he|he
      · exact e (h.trans he)
      · exact h'.ne' (h.trans he)
    have hu₀ : u ≤ 10/3 := by
      rw [max_eq_right ht₀] at h
      exact (le_max_left _ _).trans_eq h.symm
    rw [flat_trace ht ht₀,flat_trace hu hu₀]

end Reserve
