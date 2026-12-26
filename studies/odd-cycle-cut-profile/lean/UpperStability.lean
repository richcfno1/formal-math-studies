import LowerStability

/-!
# The opposite endpoint

Five cuts that are constant on each class control the maximum possible
distance from bipartiteness. Near equality the neighboring sums are
pinned down linearly, and their deviations cancel in the capacity bound.
-/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ}
    {d r : ℝ} {a : V → I}

def balanced (_ : I) : ℝ := 1/5

def adjacent (m : I → ℝ) (i : I) : ℝ := m i + m (nx i)

theorem adjacent_sum (hw : Prob w) (a : V → I) :
    ∑ i, adjacent (size w a) i = 2 := by
  simp only [adjacent,sum_add_distrib, shift_sum, size_total hw]
  norm_num

theorem adjacent_nonneg (hw : Prob w) (a : V → I) (i : I) :
    0 ≤ adjacent (size w a) i := add_nonneg (mass_nonneg hw _) (mass_nonneg hw _)

theorem seam_cap (h : RingModel w A a d) (i : I) :
    4 * (loss w A (fun x => seam i (a x)) + hole w A a i) ≤
      adjacent (size w a) i ^ 2 := by
  rw [seam_loss h, hole, adjacent]
  linarith [sq_nonneg (size w a i - size w a (nx i))]

theorem model_upper (h : RingModel w A a d) :
    ∃ b, loss w A b ≤ 1/25 := by
  have hi : ∃ i, adjacent (size w a) i ≤ 2/5 := by
    by_contra! hn
    have ht := adjacent_sum h.prob a
    rw [five_sum] at ht
    linarith [hn 0,hn 1,hn 2,hn 3,hn 4]
  obtain ⟨i,hi⟩ := hi
  refine ⟨fun x => seam i (a x), ?_⟩
  nlinarith [seam_cap h i,hole_pos h i,adjacent_nonneg h.prob a i]

theorem adjacent_floor (h : RingModel w A a d) (hr : ∀ b, r ≤ loss w A b) (i : I) :
    2/5 - 10*(1/25-r) ≤ adjacent (size w a) i := by
  obtain ⟨b,hb⟩ := model_upper h
  have h0 := adjacent_nonneg h.prob a i
  by_cases hi : adjacent (size w a) i ≤ 2/5
  · linarith [mul_le_mul_of_nonneg_right hi h0, seam_cap h i,
      hole_pos h i, hr (fun x => seam i (a x))]
  · linarith [hr b]

theorem balanced_window (h : RingModel w A a d) (hr : ∀ b, r ≤ loss w A b) (i : I) :
    |size w a i - 1/5| ≤ 30*(1/25-r) := by
  have hup (k : I) : size w a k ≤ 1/5 + 20*(1/25-r) := by
    have ht := size_total h.prob a
    rw [around _ k] at ht
    have h1 := adjacent_floor h hr (nx k)
    have h2 := adjacent_floor h hr (pv (pv k))
    simp only [adjacent, nx_pv] at h1 h2
    linarith
  obtain ⟨b,hb⟩ := model_upper h
  have h3 := adjacent_floor h hr i
  unfold adjacent at h3
  exact abs_le.mpr ⟨by linarith [hup (nx i)], by linarith [hup i, hr b]⟩

theorem hole_tangent (h : RingModel w A a d) (ht : 3 ≤ 8*d) (hr : ∀ b, r ≤ loss w A b)
    (i : I) :
    4 * hole w A a i ≤ 5*(1/25-r) +
      (9/10 - 10*(1/25-r)) * (adjacent (size w a) i - 2/5) := by
  have hm : adjacent (size w a) i ≤ 1/2 := by
    have h1 := mass_small h i
    have h2 := mass_small h (nx i)
    unfold high at *
    unfold adjacent
    linarith
  have he := mul_nonneg (sub_nonneg.mpr (adjacent_floor h hr i)) (sub_nonneg.mpr hm)
  linarith [hr (fun x => seam i (a x)), seam_cap h i]

theorem upper_stability (h : RingModel w A a d) (ht : 3 ≤ 8*d) (hr : ∀ b, r ≤ loss w A b) :
    discrepancy (size w a) balanced ≤ 150*(1/25-r) ∧
    4 * missing w A a ≤ 25*(1/25-r) := by
  constructor
  · have he := sum_le_sum (s := univ) fun i _ => balanced_window h hr i
    rw [five_sum,five_sum] at he
    rw [discrepancy,five_sum]
    unfold balanced
    linarith
  · have he := sum_le_sum (s := univ) fun i _ => hole_tangent h ht hr i
    rw [← mul_sum,sum_add_distrib, ← mul_sum _ _ (9/10 - 10*(1/25-r)), sum_sub_distrib, adjacent_sum h.prob] at he
    norm_num [I] at he
    unfold missing
    linarith

theorem model_max_iff (h : RingModel w A a d) (ht : 3 ≤ 8*d) :
    (∀ b, 1/25 ≤ loss w A b) ↔ A = full a ∧ size w a = balanced := by
  constructor
  · intro hr
    obtain ⟨h1,h2⟩ := upper_stability h ht hr
    exact ⟨(no_holes h).mp (le_antisymm (by linarith) (missing_pos h)),
      discrepancy_zero (le_antisymm (by linarith) (discrepancy_pos _ _))⟩
  · rintro ⟨he,hm⟩ b
    subst A
    have h' : RingModel w (full a) a (2/5) := by
      refine ⟨h.prob,h.kernel,fun x => ?_,h.onto,h.shape⟩
      rw [full_row,hm]
      norm_num [balanced]
    have hl := model_lower h' (by norm_num [low]) b
    norm_num [low] at hl
    linarith

end
end OddCut
