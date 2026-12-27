import Cutoff

/-! Existence, uniqueness and an isolating interval for the cutoff. -/

noncomputable section
namespace Ancillary

theorem power_gap {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    y^k - x^k ≤ k * (y^2 - x^2) := by
  have z := hx.trans h
  have q : 0 ≤ y^2 - x^2 := by nlinarith
  induction k, hk using Nat.le_induction with
  | base => push_cast; linarith
  | succ k hk ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have t : y^k ≤ y := by
      simpa using pow_le_pow_of_le_one z hy (show 1 ≤ k by omega)
    have a := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr h)
    have b := mul_le_mul_of_nonneg_left ih hx
    have c := mul_le_of_le_one_left (show 0 ≤ (k : ℝ)*(y^2-x^2) by positivity) (h.trans hy)
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]

theorem transition_decreases {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) :
    transition y < transition x := by
  have q : 0 ≤ y^2 - x^2 := by nlinarith
  have a := power_gap hx h.le hy (show 2 ≤ 5 by decide)
  have b := power_gap hx h.le hy (show 2 ≤ 6 by decide)
  have c := power_gap hx h.le hy (show 2 ≤ 7 by decide)
  have d := power_gap hx h.le hy (show 2 ≤ 8 by decide)
  push_cast at a b c d
  unfold transition
  linarith [pow_le_pow_left₀ hx h.le 3,pow_le_pow_left₀ hx h.le 4]

theorem unique_cutoff : ∃! t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ transition t = 0 := by
  have c : Continuous transition := by unfold transition; fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    c.continuousOn (show (0 : ℝ) ∈ Set.Icc (transition 1) (transition 0)
      from by norm_num [transition])
  refine ⟨t,⟨ht.1,ht.2,e⟩,?_⟩
  rintro y ⟨a,b,g⟩
  rcases lt_trichotomy y t with h|h|h
  · linarith [transition_decreases a h ht.2]
  · exact h
  · linarith [transition_decreases ht.1 h b]

def cutoff : ℝ := Classical.choose unique_cutoff.exists

theorem cutoff_spec : 0 ≤ cutoff ∧ cutoff ≤ 1 ∧ transition cutoff = 0 :=
  Classical.choose_spec unique_cutoff.exists

theorem cutoff_iff {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ transition t ↔ t ≤ cutoff := by
  obtain ⟨a,b,e⟩ := cutoff_spec
  constructor
  · intro y
    by_contra! z
    linarith [transition_decreases a z hu]
  · intro y
    rcases y.eq_or_lt with rfl|z
    · exact e.ge
    · linarith [transition_decreases ht z b]

theorem cutoff_bounds : 1598/10000 ≤ cutoff ∧ cutoff < 1599/10000 := by
  constructor
  · exact (cutoff_iff (by norm_num) (by norm_num)).mp (by norm_num [transition])
  · by_contra! h
    have e := (cutoff_iff (by norm_num) (by norm_num)).mpr h
    norm_num [transition] at e

theorem passes_classified {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    passes n t ↔ n ≤ 5 ∨ n = 6 ∧ t ≤ cutoff := by
  rcases lt_or_ge n 7 with h|h
  · obtain rfl|rfl|rfl : n = 4 ∨ n = 5 ∨ n = 6 := by omega
    · exact iff_of_true (size_4 ht) (by omega)
    · exact iff_of_true (size_5 ht) (by omega)
    · rw [size_6 ht,cutoff_iff ht hu]
      simp
  · exact iff_of_false (size_large h ht hu) (by omega)

end Ancillary
