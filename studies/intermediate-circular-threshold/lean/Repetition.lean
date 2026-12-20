import Repetition.Intermediate

/-!
# The intermediate circular repetition threshold

The main result is proved in Repetition.Intermediate. Here we state the
formula in full and derive the other two thresholds as corollaries.
-/
namespace Repetition

/-- All alphabet sizes, including the exceptional binary value. -/
theorem all_alphabets (n : ℕ) (hn : 2 ≤ n) :
    CRTI n =
      if n = 2 then 7 / 3 else if n = 3 then 7 / 4 else if n = 4 then 7 / 5
      else (n : ℝ) / ((n : ℝ) - 1) := by
  rw [intermediate_threshold n hn]
  by_cases two : n = 2 <;> simp [intermediateValue,ordinaryValue,two]

/-- A finite-list statement displaying the order of the length quantifiers. -/
theorem every_sufficiently_large_length (n : ℕ) (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ L, N < L → ∃ w : List (Fin n), w.length = L ∧
      ∀ z, Conjugate w z → ∀ x, Factor x z → 0 < x.length →
        ∀ p, LeastPeriod x p → (x.length : ℝ) / p ≤ CRTI n :=
  (sharp_endpoint n hn).1

private theorem weak_endpoint (n : ℕ) (hn : 2 ≤ n) :
    Weak n (PlusFree (ordinaryValue n)) := by
  by_cases two : n = 2
  · subst n
    have ratio : ordinaryValue 2 = ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
      norm_num [ordinaryValue]
    rw [ratio]
    exact (often_iff (endpoint_length_iff (n:=2) (a:=2) (b:=1)
      (by decide) (by decide))).mpr Small.upper2
  · have h := endpoint n hn
    rw [intermediateValue,ite_eq_right two] at h
    obtain ⟨N,h⟩ := h
    exact fun t => ⟨t+N+1,by omega,h _ (by omega)⟩

theorem other_bounds (n : ℕ) (hn : 2 ≤ n) :
    weakBounds n = Set.Ioi (ordinaryValue n) ∧
    linearBounds n = Set.Ioi (ordinaryValue n) := by
  have lo (β : ℝ) (h : Linear n (Strict β)) : ordinaryValue n < β := by
    obtain ⟨m,hm,ok⟩ := h (Threshold.limit n)
    exact linear_obstruction hn hm.le ok
  have hi (β : ℝ) (lt : ordinaryValue n < β) : Weak n (Strict β) := by
    intro t
    obtain ⟨m,hm,ok⟩ := weak_endpoint n hn t
    exact ⟨m,hm,relax lt ok⟩
  have cut (β : ℝ) (h : Weak n (Strict β)) : Linear n (Strict β) := by
    intro t
    obtain ⟨m,hm,ok⟩ := h t
    exact ⟨m,hm,cut_circle ok⟩
  constructor
  · ext β
    exact ⟨fun h => lo β (cut β h.2),fun h => ⟨weak_gt (hi β h),hi β h⟩⟩
  · ext β
    exact ⟨fun h => lo β h.2,fun h => ⟨linear_gt (cut β (hi β h)),cut β (hi β h)⟩⟩

theorem other_thresholds (n : ℕ) (hn : 2 ≤ n) :
    CRTW n = ordinaryValue n ∧ RT n = ordinaryValue n := by
  unfold CRTW RT
  rw [(other_bounds n hn).1,(other_bounds n hn).2,csInf_Ioi]
  exact ⟨rfl,rfl⟩

theorem same_three (n : ℕ) (hn : 3 ≤ n) :
    CRTI n = CRTW n ∧ CRTW n = RT n := by
  have h : 2 ≤ n := by omega
  obtain ⟨w,l⟩ := other_thresholds n h
  rw [intermediate_threshold n h,intermediateValue,ite_eq_right (by omega : n ≠ 2),w,l]
  exact ⟨rfl,rfl⟩

/-- Currie, Mol and Rampersad, end of Section 1.
Also Mol and Rampersad, Conjecture 1. -/
theorem currie_mol_rampersad (n : ℕ) (hn : 4 ≤ n) :
    CRTI n = CRTW n ∧ CRTW n = RT n :=
  same_three n (by omega)

theorem binary : CRTI 2 = 7 / 3 ∧ CRTW 2 = 2 ∧ RT 2 = 2 := by
  obtain ⟨w,l⟩ := other_thresholds 2 (by decide)
  rw [all_alphabets 2 (by decide),w,l]
  norm_num [ordinaryValue]

end Repetition
