import Geometry

/-! A real spine with two labeled leaves at each attachment site. -/

namespace SpanScale
noncomputable section
open scoped Classical

def TreeLaw {X : Type} (D : MatrixOn X) :=
  ∀ a b c d, D a b + D c d ≤ max (D a c + D b d) (D a d + D b c)

def spine {I : Type} (c : I → ℝ) (H : ℝ) : MatrixOn (I × Bool) :=
  fun x y => if x = y then 0 else 2*H + |c x.1 - c y.1|

variable {I : Type} {H : ℝ}

theorem spine_edge (c : I → ℝ) {x y : I × Bool} (e : x ≠ y) :
    spine c H x y = 2*H + |c x.1 - c y.1| := ite_eq_right e

theorem spine_nonneg (c : I → ℝ) (hH : 0 < H) (x y : I × Bool) :
    0 ≤ spine c H x y := by
  unfold spine
  split
  · exact le_rfl
  linarith [abs_nonneg (c x.1 - c y.1)]

theorem spine_metric (c : I → ℝ) (hH : 0 < H) : MetricLaw (spine c H) := by
  have diag : ∀ x, spine c H x x = 0 := by intro x; simp [spine]
  refine ⟨⟨diag,?_,?_⟩,?_⟩
  · intro x y
    by_cases e : x = y
    · rw [e]
    rw [spine_edge c e, spine_edge c (Ne.symm e), abs_sub_comm]
  · intro x y z
    by_cases e : x = y
    · simp [e,diag]
    by_cases f : y = z
    · simp [f,diag]
    by_cases g : x = z
    · rw [g, diag]
      exact add_nonneg (spine_nonneg c hH _ _) (spine_nonneg c hH _ _)
    rw [spine_edge c e,spine_edge c f,spine_edge c g]
    linarith [abs_sub_le (c x.1) (c y.1) (c z.1)]
  intro x y ne
  rw [spine_edge c ne]
  linarith [abs_nonneg (c x.1 - c y.1)]

theorem line_tree : TreeLaw (fun a b : ℝ => |a-b|) := by
  intro a b c d
  dsimp only
  rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr k)]
    apply le_max_of_le_right
    linarith [neg_le_abs (a-d),le_abs_self (b-c)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr k)]
    apply le_max_of_le_left
    linarith [neg_le_abs (a-c),le_abs_self (b-d)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr k)]
    apply le_max_of_le_left
    linarith [le_abs_self (a-c),neg_le_abs (b-d)]
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr k)]
  apply le_max_of_le_right
  linarith [le_abs_self (a-d),neg_le_abs (b-c)]

theorem distinct_tree {X : Type} {D : MatrixOn X} (h : Law D)
    (test : ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      D a b + D c d ≤ max (D a c + D b d) (D a d + D b c)) :
    TreeLaw D := by
  intro a b c d
  by_cases ab : a = b
  · subst b
    apply le_max_of_le_left
    rw [h.diag,zero_add,h.symm a c]
    exact h.tri _ _ _
  by_cases cd : c = d
  · subst d
    apply le_max_of_le_left
    rw [h.diag,add_zero,h.symm b c]
    exact h.tri _ _ _
  by_cases ac : a = c
  · subst c
    apply le_max_of_le_right
    rw [h.symm b a,add_comm]
  by_cases ad : a = d
  · subst d
    apply le_max_of_le_left
    rw [h.symm b a,h.symm c a,add_comm]
  by_cases bc : b = c
  · subst c
    exact le_max_left _ _
  by_cases bd : b = d
  · subst d
    apply le_max_of_le_right
    rw [h.symm c b]
  exact test a b c d ab cd ac ad bc bd

theorem spine_tree (c : I → ℝ) (hH : 0 < H) : TreeLaw (spine c H) := by
  refine distinct_tree (spine_metric c hH).1 ?_
  intro x y z w xy zw xz xw yz yw
  rw [spine_edge c xy,spine_edge c zw,spine_edge c xz,spine_edge c xw,
    spine_edge c yz,spine_edge c yw]
  rcases le_max_iff.mp (line_tree (c x.1) (c y.1) (c z.1) (c w.1)) with h|h
  · apply le_max_of_le_left
    linarith
  apply le_max_of_le_right
  linarith

end
end SpanScale
