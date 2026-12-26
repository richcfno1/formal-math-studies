import Base

/-!
The tree inequality with a quantitative degree defect.

Each positive edge sends the degree-weighted logarithm to a new root by Jensen's
inequality. Vertices of degree zero have zero weight in this computation.
A final tangent at the degree times a power of the edge density transfers the
logarithmic estimate to the ordinary homomorphism density.
-/

open Real

namespace Theta

/-- Tangent at a positive scale, in a form that avoids division. -/
theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rwa [mul_sub x (y / x), mul_div_cancel₀ y hx.ne', mul_one] at h'

/-- Splitting the logarithm at the arithmetic midpoint gains a quadratic term. -/
theorem entropy_quad {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1) :
    (x - y)^2 ≤ 4 * (x * log x - x * log y - x + y) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    nlinarith only [hy, hy']
  have hm : 0 < (x + y) / 2 := by linarith only [h, hy]
  have hm' : (x + y) / 2 ≤ 1 := by linarith only [hx', hy']
  have h₁ := mul_le_mul_of_nonneg_left (log_tangent h hm) hm.le
  have h₂ := mul_le_mul_of_nonneg_left (log_tangent hm hy) h.le
  have h₃ := mul_le_mul_of_nonneg_right hm' (sq_nonneg (x - y))
  apply le_of_mul_le_mul_left _ hm
  linarith only [h₁, h₂, h₃]

variable {V : Type} [Fintype V]

/-- Averaging a step sends the uniform measure to the degree-weighted measure. -/
theorem avg_step_deg (W : Host V) (f : V → ℝ) :
    avg (step W f) = avg (fun x => deg W x * f x) := by
  change avg (fun x => step W f x) = _
  have h := adjoint W (fun _ => 1) f
  simpa only [step, deg, mul_one, one_mul] using h.symm

theorem root_zero_edges (W : Host V) (t : Tree) (h : edges t = 0) (x : V) :
    root W t x = 1 := by
  induction t with
  | point => rfl
  | edge t ht => simp [edges] at h
  | fork t u ht hu =>
    rw [edges] at h
    simp only [root, ht (by omega), hu (by omega), mul_one]

variable [Nonempty V]

theorem avg_pos_at {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {x : V} (hx : 0 < f x) :
    0 < avg f :=
  div_pos (Finset.sum_pos' (fun y _ => hf y) ⟨x, Finset.mem_univ _, hx⟩)
    (Nat.cast_pos.mpr Fintype.card_pos)

theorem neighbor_deg_pos (W : Host V) {x y : V} (h : 0 < W.w x y) : 0 < deg W y :=
  avg_pos_at (W.lo y) (x := x) ((W.symm x y) ▸ h : 0 < W.w y x)

theorem root_pos (W : Host V) (t : Tree) (x : V) (hd : 0 < deg W x) :
    0 < root W t x := by
  induction t generalizing x with
  | point => exact zero_lt_one
  | fork t u ht hu => exact mul_pos (ht x hd) (hu x hd)
  | edge t ht =>
    have hex : ∃ y, 0 < W.w x y := by
      by_contra h
      have h₀ : avg (W.w x) ≤ avg (fun _ : V => (0 : ℝ)) :=
        avg_mono fun y => le_of_not_gt fun h' => h ⟨y, h'⟩
      rw [avg_const] at h₀
      exact hd.not_ge h₀
    obtain ⟨y, hy⟩ := hex
    exact avg_pos_at (f := fun z => W.w x z * root W t z)
      (fun z => mul_nonneg (W.lo x z) (root_lo W t z))
      (mul_pos hy (ht y (neighbor_deg_pos W hy)))

/-- The Jensen step at one root. No logarithm identity is used at an isolated vertex. -/
theorem edge_log_bound (W : Host V) (t : Tree) (x : V) :
    step W (fun y => log (root W t y)) x + deg W x * log (deg W x) ≤
      deg W x * log (step W (root W t) x) := by
  rcases (deg_lo W x).eq_or_lt with hd | hd
  · have hz : ∀ y, W.w x y = 0 := by
      intro y
      exact le_antisymm (le_of_not_gt fun h =>
        hd.ge.not_gt (avg_pos_at (W.lo x) (x := y) h)) (W.lo x y)
    simp only [← hd, step, hz, zero_mul, avg_const, add_zero, le_refl]
  · have hs : 0 < step W (root W t) x := root_pos W (.edge t) x hd
    let m := step W (root W t) x / deg W x
    have hm : 0 < m := div_pos hs hd
    have ha : avg (fun y => m * (W.w x y * log (root W t y) - W.w x y * log m)) ≤
        avg (fun y => W.w x y * root W t y - W.w x y * m) := by
      apply avg_mono
      intro y
      rcases (W.lo x y).eq_or_lt with hw | hw
      · simp [← hw]
      · have hy := log_tangent hm (root_pos W t y (neighbor_deg_pos W hw))
        linarith only [mul_le_mul_of_nonneg_left hy hw.le]
    rw [avg_mul, avg_sub, avg_mul_right (W.w x) (log m), avg_sub,
      avg_mul_right (W.w x) m] at ha
    change m * (step W (fun y => log (root W t y)) x - deg W x * log m) ≤
      step W (root W t) x - deg W x * m at ha
    rw [show deg W x * m = step W (root W t) x from mul_div_cancel₀ _ hd.ne',
      sub_self, ← mul_zero m] at ha
    have hb := le_of_mul_le_mul_left ha hm
    dsimp [m] at hb
    rw [log_div hs.ne' hd.ne'] at hb
    linarith only [hb]

/-- The contribution of each edge to the weighted logarithm is at least the
degree entropy, independent of how the tree is rooted. -/
theorem tree_entropy (W : Host V) (t : Tree) :
    (edges t : ℝ) * avg (fun x => deg W x * log (deg W x)) ≤
      avg (fun x => deg W x * log (root W t x)) := by
  induction t with
  | point => simp [edges, root, avg_const]
  | edge t ht =>
    have h := avg_mono (edge_log_bound W t)
    rw [avg_add, avg_step_deg] at h
    rw [edges, Nat.cast_add, Nat.cast_one, add_mul, one_mul, root]
    exact le_trans (add_le_add_left ht _) h
  | fork t u ht hu =>
    rw [edges, Nat.cast_add, add_mul]
    refine le_trans (add_le_add ht hu) ?_
    rw [← avg_add]
    apply avg_mono
    intro x
    rcases (deg_lo W x).eq_or_lt with hd | hd
    · simp [← hd]
    · rw [root, log_mul (root_pos W t x hd).ne' (root_pos W u x hd).ne', mul_add]

/-- Degree entropy minus its constant-density value controls variance. -/
theorem degree_entropy_gap (W : Host V) (hp : 0 < p W) :
    variance W ≤ 4 * (avg (fun x => deg W x * log (deg W x)) - p W * log (p W)) := by
  have h := avg_mono fun x => entropy_quad (deg_lo W x) (deg_hi W x) hp (p_hi W)
  rw [avg_mul, avg_add, avg_sub, avg_sub, avg_mul_right (deg W) (log (p W)),
    avg_const, show avg (deg W) = p W from rfl, sub_add_cancel] at h
  exact h

/-- Tangency at the local scale d(x) p^k. -/
theorem root_tangent (W : Host V) (t : Tree) (k : ℕ) (hp : 0 < p W) (x : V) :
    p W ^ k * (deg W x * log (root W t x) - deg W x * log (deg W x) -
      deg W x * (k * log (p W))) ≤ root W t x - p W ^ k * deg W x := by
  rcases (deg_lo W x).eq_or_lt with hd | hd
  · simpa only [← hd, zero_mul, sub_zero, mul_zero] using root_lo W t x
  · have h := log_tangent (mul_pos (pow_pos hp k) hd) (root_pos W t x hd)
    rw [log_mul (pow_pos hp k).ne' hd.ne', log_pow] at h
    linarith only [h]

/-- Degree entropy is retained once for every edge except the one used for
the final change of measure. -/
theorem tree_entropy_gain (W : Host V) (t : Tree) (k : ℕ) (he : edges t = k + 1)
    (hp : 0 < p W) :
    p W ^ k * k * (avg (fun x => deg W x * log (deg W x)) - p W * log (p W)) ≤
      avg (root W t) - p W ^ edges t := by
  have h := avg_mono (root_tangent W t k hp)
  rw [avg_mul, avg_sub, avg_sub, avg_mul_right (deg W) (k * log (p W)), avg_sub,
    avg_mul, show avg (deg W) = p W from rfl] at h
  have hs := tree_entropy W t
  rw [he, Nat.cast_add, Nat.cast_one] at hs
  rw [he, pow_succ]
  linarith only [h, mul_le_mul_of_nonneg_left hs (pow_pos hp k).le]

theorem tree_gap_scaled (W : Host V) (t : Tree) (ht : 1 ≤ edges t) (hp : 0 < p W) :
    p W ^ (edges t - 1) * ((edges t - 1 : ℕ) : ℝ) * variance W ≤
      4 * (avg (root W t) - p W ^ edges t) := by
  let k := edges t - 1
  have hg := tree_entropy_gain W t k (Nat.sub_add_cancel ht).symm hp
  have hq : 0 ≤ p W ^ k * (k : ℝ) := mul_nonneg (pow_pos hp k).le (Nat.cast_nonneg _)
  change p W ^ k * (k : ℝ) * variance W ≤ _
  linarith only [hg, mul_le_mul_of_nonneg_left (degree_entropy_gap W hp) hq]

theorem tree_gap (W : Host V) (t : Tree) (ht : 2 ≤ edges t) (hp : 0 < p W) :
    p W ^ (edges t - 1) * variance W ≤ 4 * (avg (root W t) - p W ^ edges t) := by
  refine le_trans ?_ (tree_gap_scaled W t (by omega) hp)
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  exact le_mul_of_one_le_right (pow_pos hp _).le (Nat.one_le_cast.mpr (by omega))

theorem tree_lower (W : Host V) (t : Tree) : p W ^ edges t ≤ avg (root W t) := by
  by_cases h : edges t = 0
  · rw [h, pow_zero, show root W t = (fun _ => 1) from funext (root_zero_edges W t h),
      avg_const]
  rcases (p_lo W).eq_or_lt with hp | hp
  · rw [← hp, zero_pow h]
    exact avg_nonneg (root_lo W t)
  have hg := tree_gap_scaled W t (by omega) hp
  have hn : 0 ≤ p W ^ (edges t - 1) * ((edges t - 1 : ℕ) : ℝ) * variance W :=
    mul_nonneg (mul_nonneg (pow_pos hp _).le (Nat.cast_nonneg _)) (energy_nonneg _)
  linarith only [hg, hn]

end Theta
