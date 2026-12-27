import Harmonic

/-! Locate all minimizing approval counts. In particular, ties in the
integer minimum can involve only consecutive indices. -/

namespace Approval
open Finset
noncomputable section
variable {r d k s t : ℕ}

def Crossing (r d s : ℕ) : Prop :=
  (0 < s → cutoff r (s-1) ≤ d+r) ∧ d+r ≤ cutoff r s

theorem crossing_min (hd : 0 < d) (hc : Crossing r d s) (n : ℕ) :
    piece harm r d s ≤ piece harm r d n := by
  rcases le_total s n with h | h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact ih.trans ((step_test hd r j).2.mpr (hc.2.trans ((cutoff_strict r).monotone hj)))
  · suffices aux : ∀ m, n ≤ m → m ≤ s → piece harm r d m ≤ piece harm r d n from
      aux s h le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjs
      have he := ((cutoff_strict r).monotone (show j ≤ s-1 by omega)).trans (hc.1 (by omega))
      exact ((step_test hd r j).1.mpr he).trans (ih (by omega))

theorem minimizer_iff (hd : 0 < d) (hs : s ≤ d+r) :
    piece harm r d s = profile harm r d ↔ Crossing r d s := by
  constructor
  · intro h
    constructor
    · intro hs0
      have he := (step_test hd r (s-1)).1
      rw [Nat.sub_add_cancel hs0] at he
      exact he.mp (h.trans_le (profile_le harm (by omega)))
    · by_cases hlt : s < d+r
      · exact (step_test hd r s).2.mp (h.trans_le (profile_le harm hlt))
      unfold cutoff
      split <;> nlinarith
  · intro hc
    obtain ⟨n,_,hn⟩ := profile_attained harm r d
    exact le_antisymm ((crossing_min hd hc n).trans_eq hn) (profile_le harm hs)

theorem adjacent (h : Crossing r d s) (h' : Crossing r d t) (hst : s < t) :
    t = s+1 ∧ cutoff r s = d+r := by
  have hu := h'.1 (by omega)
  have hl := h.2
  have he : t - 1 ≤ s := (cutoff_strict r).le_iff_le.mp (hu.trans hl)
  exact ⟨by omega, le_antisymm (((cutoff_strict r).monotone (by omega : s ≤ t-1)).trans hu) hl⟩

theorem harmonic_value (hd : 0 < d) (hs : s ≤ d+r) (hc : Crossing r d s) :
    IsLeast (ratios harm r d) ((top (d+r) s : ℝ) / base r d s) := by
  rw [← harmonic_piece hd, (minimizer_iff hd hs).mpr hc]
  exact harmonic_exact r hd

theorem unrestricted_contact (hk : 0 < k) (hs : s ≤ k) :
    piece harm 0 k s = profile harm 0 k ↔ s*(s+1) ≤ k+1 ∧ k+1 ≤ (s+1)*(s+2) := by
  rw [minimizer_iff hk (by omega), Crossing, cutoff, cutoff]
  simp only [Nat.not_lt_zero, ite_false, add_zero]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨?_, by nlinarith⟩
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · simp
    specialize h1 hp
    rw [show s = s-1+1 from (Nat.sub_add_cancel hp).symm]
    nlinarith
  · rintro ⟨h1,h2⟩
    refine ⟨fun hp => ?_, by nlinarith⟩
    rw [show s = s-1+1 from (Nat.sub_add_cancel hp).symm] at h1
    nlinarith

end
end Approval
