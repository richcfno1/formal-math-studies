import WorstCase

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

def tests (n : ℕ) := range (n / 2 + 1)

theorem tests_ne (n : ℕ) : (tests n).Nonempty :=
  ⟨0,mem_range.mpr (by omega)⟩

theorem mem_tests : k ∈ tests n ↔ 2*k ≤ n := by
  rw [tests,mem_range]
  omega

def margin (n : ℕ) (s : ℝ) : ℝ → ℝ :=
  (tests n).inf' (tests_ne n) (fun k => score n k s)

theorem margin_continuous (n : ℕ) (s : ℝ) : Continuous (margin n s) := by
  unfold margin
  apply Continuous.finset_inf'
  intro k _
  unfold score value level tip
  fun_prop

theorem margin_test {t : ℝ} :
    t ≤ margin n s r ↔ ∀ k : ℕ, 2*k ≤ n → t ≤ score n k s r := by
  simp only [margin, Finset.inf'_apply, le_inf'_iff, mem_tests]

theorem margin_attained (n : ℕ) (s r : ℝ) :
    ∃ k : ℕ, 2*k ≤ n ∧ margin n s r = score n k s r := by
  rw [margin,Finset.inf'_apply]
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' (tests_ne n) (fun k => score n k s r)
  exact ⟨j,mem_tests.mp hj,he⟩

theorem score_gain (hn : 3 ≤ n) (hk : 2*k ≤ n)
    {q : ℝ} (hs : s ≤ 1) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ s) :
    (n : ℝ)*(q-r) ≤ score n k s r - score n k s q := by
  have hn' := size_real hn
  have hk' := card_limit.mp hk
  have hm : (k : ℝ) < n - 1 := by linarith
  have ha := level_bounds (by linarith) hk' hm (hr.trans hrq) s
  have hb := level_bounds (by linarith) hk' hm hr s
  have hm' : level n (n-1) k s q ≤ level n (n-1) k s r := by
    have hh := mul_le_mul_of_nonneg_right hrq
      (div_nonneg (sub_nonneg.mpr hk') (sub_pos.mpr hm).le)
    unfold level
    linarith
  have hL : -1 ≤ tip s q := by unfold tip; linarith
  have h1 := arc_gain hL (show tip s r ≤ 1 by unfold tip; linarith)
    (show tip s q ≤ tip s r by unfold tip; linarith)
  have h2 := arc_gain (hL.trans ha.1) (hb.2.trans hs) hm'
  have hu := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have hv := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hm).le
  unfold score value
  linarith only [hu,hv,mass_identity hm n s r,mass_identity hm n s q]

theorem margin_gain (hn : 3 ≤ n) {q : ℝ} (hs : s ≤ 1)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ s) :
    (n : ℝ)*(q-r) ≤ margin n s r - margin n s q := by
  obtain ⟨k,hk,he⟩ := margin_attained n s r
  have h := (margin_test.mp (le_refl (margin n s q))) k hk
  linarith only [score_gain hn hk hs hr hrq hq,h,he]

theorem zero_load (n : ℕ) (s : ℝ) : margin n s 0 = n * arcsin s := by
  obtain ⟨k,_,he⟩ := margin_attained n s 0
  rw [he]
  simp only [score, value, level, tip, zero_mul, mul_zero, sub_zero]
  ring

theorem symmetric_test (hn : 3 ≤ n) (s : ℝ) : score n 1 s s = 0 := by
  have hp : 0 < (n : ℝ) - 2 := by linarith [size_real hn]
  have he : level n (n-1) 1 s s = 0 := by
    unfold level
    rw [mul_one, show (n : ℝ)-1-1 = n-2 by ring, div_self hp.ne']
    ring
  simp only [score, value, Nat.cast_one, he, tip, show s-2*s = -s by ring, arcsin_neg,
    arcsin_zero]
  ring

theorem robust_cap (hn : 3 ≤ n) (hs : 0 ≤ s) (hs' : s ≤ 1) (hr : 0 ≤ r)
    (h : Robust n s r w) : r ≤ s := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have he : i ≠ j := by simp [i,j]
  let y : Fin n → ℝ := fun k => (if i = k then r else 0) - (if j = k then r else 0)
  have hy : Load y r := by
    constructor
    · simp [y, sum_sub_distrib]
    · intro k
      unfold y
      split <;> split <;> simp [abs_of_nonneg hr,hr]
  obtain ⟨u,hu⟩ := h y hy
  obtain ⟨c,hc⟩ := hu.2.2
  have ha := (bounds_of_state hs hs' hu hc i).2.1
  have hb := (bounds_of_state hs hs' hu hc j).1
  simp [y, he, he.symm] at ha hb
  linarith

def Threshold (n : ℕ) (s w R : ℝ) :=
  0 ≤ R ∧ R ≤ s ∧ margin n s R = |w|

theorem threshold_exists (hn : 3 ≤ n) (hs : 0 ≤ s)
    (hw : |w| ≤ n * arcsin s) : ∃ R, Threshold n s w R := by
  have ha : margin n s s ≤ |w| := by
    have h := margin_test.mp (le_refl (margin n s s)) 1 (by omega)
    rw [symmetric_test hn] at h
    exact h.trans (abs_nonneg _)
  obtain ⟨R,⟨hr,hr'⟩,he⟩ := intermediate_value_Icc' hs (margin_continuous n s).continuousOn
    (show |w| ∈ Set.Icc _ _ from ⟨ha, by rwa [zero_load]⟩)
  exact ⟨R,hr,hr',he⟩

theorem threshold_rule (hn : 3 ≤ n) (hs : s ≤ 1) {R : ℝ}
    (hR : Threshold n s w R) (hr : 0 ≤ r) : Robust n s r w ↔ r ≤ R := by
  obtain ⟨ha,hb,he⟩ := hR
  have hp : 0 < (n : ℝ) := by linarith [size_real hn]
  constructor
  · intro h
    have hc := robust_cap hn (ha.trans hb) hs hr h
    have hm := margin_test.mpr ((robust_iff hn hs hr hc).mp h)
    by_contra! h'
    linarith only [margin_gain hn hs ha h'.le hc, he, hm, mul_pos hp (sub_pos.mpr h')]
  · intro h
    rw [robust_iff hn hs hr (h.trans hb), ← margin_test, ← he]
    linarith only [margin_gain hn hs hr h hb, mul_nonneg hp.le (sub_nonneg.mpr h)]

theorem threshold_unique (hn : 3 ≤ n) (hs : s ≤ 1) {R Q : ℝ}
    (hR : Threshold n s w R) (hQ : Threshold n s w Q) : R = Q :=
  le_antisymm ((threshold_rule hn hs hQ hR.1).mp ((threshold_rule hn hs hR hR.1).mpr le_rfl))
    ((threshold_rule hn hs hR hQ.1).mp ((threshold_rule hn hs hQ hQ.1).mpr le_rfl))

end PhaseLock
