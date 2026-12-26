import Ballot

/-! Finite minimization over an integer approval count. The two committees
have `r` common and `d` private names each. -/

namespace Approval
open Finset
noncomputable section

variable {a : ℕ → ℝ} {r d s t : ℕ} {q : ℝ}

/-- The value of the current committee on an extremal two-type profile. -/
def num (r d s : ℕ) (x : ℝ) : ℝ := s + x * (d + r - s : ℝ)

/-- The comparison value on the same profile. -/
def den (r d s : ℕ) (x : ℝ) : ℝ := d + min r s + x * (r - min r s : ℝ)

def piece (a : ℕ → ℝ) (r d s : ℕ) : ℝ := num r d s (a s) / den r d s (a s)

def profile (a : ℕ → ℝ) (r d : ℕ) : ℝ :=
  ((range (d+r+1)).image (piece a r d)).min'
    ((nonempty_range_iff.mpr (Nat.succ_ne_zero _)).image _)

theorem profile_attained (a : ℕ → ℝ) (r d : ℕ) :
    ∃ s ≤ d + r, piece a r d s = profile a r d := by
  obtain ⟨s,hs,he⟩ := mem_image.mp (min'_mem _ (show
      ((range (d+r+1)).image (piece a r d)).Nonempty from
        (nonempty_range_iff.mpr (Nat.succ_ne_zero _)).image _))
  exact ⟨s, Nat.lt_succ_iff.mp (mem_range.mp hs), he⟩

theorem profile_le (a : ℕ → ℝ) (hs : s ≤ d + r) :
    profile a r d ≤ piece a r d s :=
  min'_le _ _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hs)))

theorem Regular.le_one (ha : Regular a) (s : ℕ) : a s ≤ 1 :=
  (ha.2.2 (Nat.zero_le s)).trans_eq ha.1

theorem den_pos (hd : 0 < d) (r s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < den r d s x := by
  have hh : (min r s : ℝ) ≤ r := min_le_left _ _
  unfold den
  rw [Nat.cast_min]
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hx (sub_nonneg.mpr hh))

theorem num_pos (ha : Regular a) (hd : 0 < d) (hs : s ≤ d + r) :
    0 < num r d s (a s) := by
  have hs' : (s : ℝ) ≤ d + (r : ℝ) := by exact_mod_cast hs
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp [num, ha.1]
    positivity
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (ha.2.1 _) (sub_nonneg.mpr hs'))

theorem profile_pos (ha : Regular a) (hd : 0 < d) (r : ℕ) :
    0 < profile a r d := by
  obtain ⟨s,hs,he⟩ := profile_attained a r d
  rw [← he, piece]
  exact div_pos (num_pos ha hd hs) (den_pos hd _ _ (ha.2.1 _))

theorem profile_le_one (ha : Regular a) (hd : 0 < d) (r : ℕ) :
    profile a r d ≤ 1 := by
  refine (profile_le a (Nat.zero_le _)).trans_eq ?_
  rw [piece, div_eq_iff (den_pos hd _ _ (ha.2.1 _)).ne']
  simp [num, den, ha.1]

theorem admissible (ha : Regular a) (hd : 0 < d) :
    q ≤ profile a r d ↔ ∀ s ≤ d + r, q * den r d s (a s) ≤ num r d s (a s) := by
  constructor
  · intro h s hs
    exact (le_div_iff₀ (den_pos hd _ _ (ha.2.1 _))).mp (h.trans (profile_le a hs))
  · intro h
    obtain ⟨t,ht,he⟩ := profile_attained a r d
    rw [← he, piece]
    exact (le_div_iff₀ (den_pos hd _ _ (ha.2.1 _))).mpr (h _ ht)

end
end Approval
