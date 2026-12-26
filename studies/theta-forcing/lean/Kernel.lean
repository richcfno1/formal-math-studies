import Approx

/-! A mean-square comparison of the full two-ended kernel with the bare path. -/

namespace Theta
noncomputable section

variable {V : Type} [Fintype V]

def hs (K : V → V → ℝ) := energy (fun z : V × V => K z.1 z.2)

theorem hs_rows (K : V → V → ℝ) : hs K = avg fun x => energy (K x) :=
  avg_pair fun x y => K x y ^ 2

theorem hs_cols (K : V → V → ℝ) : hs K = avg fun y => energy (fun x => K x y) := by
  rw [hs_rows]
  exact avg_swap fun x y => K x y ^ 2

theorem hs_nonneg (K : V → V → ℝ) : 0 ≤ hs K := energy_nonneg _

variable [Nonempty V]

theorem hs_left (f : V → ℝ) : hs (fun x _ => f x) = energy f := by
  simp only [hs_cols, avg_const]

theorem hs_right (f : V → ℝ) : hs (fun _ y => f y) = energy f := by
  simp only [hs_rows, avg_const]

theorem product_le_one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_left hb ha).trans hb'

theorem kernel_hi (W : Host V) (s : Spine) (x y : V) : kernel W s x y ≤ 1 := by
  induction s generalizing x with
  | link t u =>
    exact product_le_one (root_hi W t x)
      (mul_nonneg (W.lo x y) (root_lo W u y))
      (product_le_one (W.hi x y) (root_lo W u y) (root_hi W u y))
  | extend t s ih =>
    apply product_le_one (root_hi W t x)
    · exact avg_nonneg fun z => mul_nonneg (W.lo x z) (kernel_lo W s z y)
    · exact (avg_mono fun z => mul_le_of_le_one_right (W.lo x z) (ih z)).trans (deg_hi W x)

/-- Each side edge costs at most one degree standard deviation in the
normalized Hilbert-Schmidt norm. This holds for arbitrarily deep branches. -/
theorem kernel_error (W : Host V) (s : Spine) :
    hs (fun x y => kernel W s x y - p W ^ extra s * path W (len s - 1) x y) ≤
      (extra s : ℝ)^2 * variance W := by
  have hd : 0 ≤ variance W := energy_nonneg _
  have hu (k : ℕ) : (p W ^ k)^2 ≤ 1 := pow_le_one₀ (pow_nonneg (p_lo W) _)
    (pow_le_one₀ (p_lo W) (p_hi W))
  have h₁ (t : Tree) : hs (fun x _ => root W t x - p W ^ edges t) ≤
      (edges t : ℝ)^2 * variance W := by rw [hs_left]; exact branch_error W t
  induction s with
  | link t u =>
    have h₂ : hs (fun x y => W.w x y * root W u y - p W ^ edges u * W.w x y) ≤
        (edges u : ℝ)^2 * variance W := by
      refine le_trans (b := hs (fun _ y => root W u y - p W ^ edges u)) ?_
        (by rw [hs_right]; exact branch_error W u)
      apply energy_mono
      intro z
      dsimp only
      rw [show W.w z.1 z.2 * root W u z.2 - p W ^ edges u * W.w z.1 z.2 =
        W.w z.1 z.2 * (root W u z.2 - p W ^ edges u) by ring, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (W.lo _ _) (W.hi _ _))
    simp only [extra, len, kernel, path, Nat.sub_self, walk, Nat.cast_add, pow_add,
      mul_assoc (p W ^ edges t)]
    exact product_error _ _ _ _ (by positivity) (by positivity) hd (h₁ t) h₂
      (fun _ => hu _) (fun z => pow_le_one₀
        (mul_nonneg (W.lo _ _) (root_lo W u _))
        (product_le_one (W.hi _ _) (root_lo W u _) (root_hi W u _)))
  | extend t s ih =>
    have h₂ : hs (fun x y => (avg fun z => W.w x z * kernel W s z y) -
          p W ^ extra s * path W (len s) x y) ≤ (extra s : ℝ)^2 * variance W := by
      refine le_trans ?_ ih
      rw [hs_cols, hs_cols]
      apply avg_mono
      intro y
      convert contraction W (fun z => kernel W s z y -
        p W ^ extra s * path W (len s - 1) z y) using 2
      funext x
      have hw : path W (len s) x y =
          avg (fun z => W.w x z * path W (len s - 1) z y) := by
        conv => lhs; rw [← Nat.sub_add_cancel (len_pos s)]
        rfl
      rw [hw]
      simp only [step, mul_sub, avg_sub, mul_left_comm (W.w x _) (p W ^ extra s), avg_mul]
    simp only [extra, len, kernel, Nat.add_sub_cancel, Nat.cast_add, pow_add,
      mul_assoc (p W ^ edges t)]
    refine product_error _ _ _ _ (by positivity) (by positivity) hd (h₁ t) h₂
      (fun _ => hu _) ?_
    intro z
    exact pow_le_one₀ (avg_nonneg fun u =>
      mul_nonneg (W.lo z.1 u) (kernel_lo W s u z.2))
      ((avg_mono fun u => mul_le_of_le_one_right (W.lo z.1 u)
        (kernel_hi W s u z.2)).trans (deg_hi W z.1))

end
end Theta
