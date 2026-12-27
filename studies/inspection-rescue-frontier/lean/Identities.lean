import Base

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

omit [LinearOrder V] in
theorem Interior.large {p : ℝ} (h : Interior V p) : 3 ≤ m V := by
  have e : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast h.size
  unfold m
  linarith

omit [LinearOrder V] in
theorem Interior.positive {p : ℝ} (h : Interior V p) : 0 < p := by
  by_contra! e
  have a := h.large
  have b := h.lo
  unfold u at b
  nlinarith

omit [Fintype V] in
theorem off_symm (i j : V) : off i j = off j i := by simp [off, eq_comm]

theorem off_sum (i : V) : ∑ j, off i j = m V := by
  have h : ∀ j, off i j = 1 - (if i = j then 1 else 0 : ℝ) := by
    intro j
    unfold off
    split <;> simp
  simp [h, sum_sub_distrib, m]

omit [Fintype V] in
theorem tri_swap (i j k : V) : tri i j k = tri i k j := by
  unfold tri
  rw [off_symm k j]
  ring

omit [Fintype V] in
theorem tri_eq (i j k : V) (h : Valid i j k) : tri i j k = 1 := by
  simp [tri, off, h.1, h.2.1, h.2.2]

theorem tri_sum (i j : V) : ∑ k, tri i j k = (m V - 1) * off i j := by
  by_cases h : i = j
  · simp [tri, h, off]
  have d : ∀ k, tri i j k = off i k - (if j = k then 1 else 0 : ℝ) := by
    intro k
    by_cases g : j = k
    · subst k
      simp [tri, off, h]
    · simp [tri, off, h, g]
  simp only [d, sum_sub_distrib, off_sum, sum_ite_eq, mem_univ, ↓reduceIte]
  simp [off, h]

theorem total_tri (i : V) : ∑ j, ∑ k, tri i j k = m V * (m V - 1) := by
  simp_rw [tri_sum, ← mul_sum, off_sum, mul_comm (m V - 1)]

omit [Fintype V] in
theorem last_swap (s : Search V) (i j k : V) : s (last i j k) = s (last i k j) := by
  congr 1
  funext r
  unfold last
  rw [off_symm k j]
  ring

omit [Fintype V] in
theorem zero_case (s : Search V) (i j k : V) (h : ¬ Valid i j k) :
    tri i j k = 0 ∧ s (last i j k) = 0 := by
  have d : i = j ∨ i = k ∨ j = k := by unfold Valid at h; tauto
  have a : last i j k = 0 := by
    funext r
    rcases d with e|e|e <;> simp [last, earlier, off, e]
  rw [a, map_zero]
  rcases d with e|e|e <;> simp [tri, off, e]

omit [Fintype V] in
theorem compare_two {s : Search V} (hs : Prob s) (i j : V) :
    s (earlier i j) + s (earlier j i) = off i j := by
  rw [← map_add, ← hs.const (off i j)]
  congr 1
  funext r
  by_cases h : i = j
  · simp [h, earlier, off]
  rcases lt_or_gt_of_ne (r.injective.ne h) with d|d <;>
    simp [earlier, off, h, d, not_lt.mpr d.le]

omit [Fintype V] in
theorem compare_three {s : Search V} (hs : Prob s) (i j k : V) :
    s (last i j k) + s (last j k i) + s (last k i j) = tri i j k := by
  by_cases h : Valid i j k
  · rw [tri_eq i j k h, ← map_add, ← map_add, ← hs.mass]
    congr 1
    funext r
    have a := h.1
    have b := h.2.1
    have c := h.2.2
    simp only [Pi.add_apply, last, off, earlier, a, b.symm, c, ↓reduceIte]
    rcases lt_or_gt_of_ne (r.injective.ne a) with x|x <;>
      rcases lt_or_gt_of_ne (r.injective.ne b) with y|y <;>
      rcases lt_or_gt_of_ne (r.injective.ne c) with z|z <;>
      simp [x, y, z, not_lt.mpr x.le, not_lt.mpr y.le, not_lt.mpr z.le] <;> grind
  have j' : ¬ Valid j k i := by unfold Valid at *; grind
  have k' : ¬ Valid k i j := by unfold Valid at *; grind
  simp [(zero_case s i j k h).1, (zero_case s i j k h).2,
    (zero_case s j k i j').2, (zero_case s k i j k').2]

omit [LinearOrder V] in
theorem rotate (f : V → V → V → ℝ) :
    ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => Finset.sum_comm

theorem rank_sum {s : Search V} (hs : Prob s) :
    ∑ i, rank s i = (Fintype.card V : ℝ) * (m V / 2) := by
  have a := congrArg (fun f : V → V → ℝ => ∑ i, ∑ j, f i j)
    (funext fun i => funext fun j => compare_two hs i j)
  simp only [sum_add_distrib, off_sum, sum_const, card_univ, nsmul_eq_mul] at a
  rw [Finset.sum_comm (f := fun i j => s (earlier j i))] at a
  unfold rank
  linarith

theorem row_sum {s : Search V} (hs : Prob s) :
    ∑ i, row s i = (Fintype.card V : ℝ) * (m V * (m V - 1) / 3) := by
  have a := congrArg (fun f : V → V → V → ℝ => ∑ i, ∑ j, ∑ k, f i j k)
    (funext fun i => funext fun j => funext fun k => compare_three hs i j k)
  simp only [sum_add_distrib, total_tri, sum_const, card_univ, nsmul_eq_mul] at a
  rw [rotate (fun i j k => s (last i j k)), ← rotate (fun i j k => s (last k i j))] at a
  unfold row
  linarith

end Rescue
