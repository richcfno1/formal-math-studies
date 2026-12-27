import WalkLaws
import Spine

/-!
A positive test on the endpoints of a decorated path.

The stationary walk accumulates one log degree per step and the log rooted
weight of each decoration. A separate terminal test travels through the same
transitions. It may depend on the starting vertex. The final change of
measure uses only the degree-weighted laws on positive-degree vertices.
-/

open Real

namespace Theta
noncomputable section

variable {V : Type} [Fintype V]

/-- Expected logarithmic contribution of all decorations and traversed edges,
conditional on the initial vertex. -/
def spineLog (W : Host V) : Spine → V → ℝ
  | .link t u, x =>
      log (root W t x) + log (deg W x) + trans W (fun y => log (root W u y)) x
  | .extend t s, x =>
      log (root W t x) + log (deg W x) + trans W (spineLog W s) x

/-- Endpoint integration against a fixed positive test. -/
def tiltedRoot (W : Host V) (s : Spine) (f : V → ℝ) (x : V) : ℝ :=
  avg fun y => kernel W s x y * f y

theorem tiltedRoot_link (W : Host V) (t u : Tree) (f : V → ℝ) (x : V) :
    tiltedRoot W (.link t u) f x =
      root W t x * step W (fun y => root W u y * f y) x := by
  simp only [tiltedRoot, kernel, mul_assoc, avg_mul, step]

theorem tiltedRoot_extend (W : Host V) (t : Tree) (s : Spine) (f : V → ℝ) (x : V) :
    tiltedRoot W (.extend t s) f x = root W t x * step W (tiltedRoot W s f) x := by
  simp only [tiltedRoot, kernel, mul_assoc, avg_mul, step]
  simp only [← avg_mul_right]
  rw [avg_swap]
  simp only [mul_assoc, avg_mul]

/-- Transfer the logarithmic estimate back to uniform measure by a tangent
at d(x) p^k. The support condition makes the discarded zero-degree terms
nonnegative. -/
theorem tilt_change (W : Host V) (k : ℕ) (hp : 0 < p W) (f g : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hs : ∀ x, 0 < deg W x → 0 < f x)
    (he : ((k : ℝ) + 1) * stat W (fun x => log (deg W x)) + stat W g ≤
      stat W (fun x => log (f x))) :
    p W ^ k * (p W + k * (stat W (fun x => log (deg W x)) - p W * log (p W)) +
      stat W g) ≤ avg f := by
  have ht (x : V) :
      p W ^ k * (deg W x * log (f x) - deg W x * log (deg W x) -
        deg W x * (k * log (p W))) ≤ f x - p W ^ k * deg W x := by
    rcases (deg_lo W x).eq_or_lt with hd | hd
    · simpa only [← hd, zero_mul, sub_zero, mul_zero] using hf x
    · have h := log_tangent (mul_pos (pow_pos hp k) hd) (hs x hd)
      rw [log_mul (pow_pos hp k).ne' hd.ne', log_pow] at h
      linarith only [h]
  have h := avg_mono ht
  rw [avg_mul, avg_sub, avg_sub, avg_mul_right (deg W) (k * log (p W)), avg_sub,
    avg_mul, show avg (deg W) = p W from rfl] at h
  change p W ^ k * (stat W (fun x => log (f x)) - stat W (fun x => log (deg W x)) -
    p W * (k * log (p W))) ≤ avg f - p W ^ k * p W at h
  linarith only [h, mul_le_mul_of_nonneg_left he (pow_pos hp k).le]

variable [Nonempty V]

/-- A local Jensen inequality that also propagates positivity. The hypothesis
is needed only on the support of the stationary distribution. -/
theorem tilt_step (W : Host V) (x : V) (hd : 0 < deg W x) (f g : V → ℝ)
    (hfg : ∀ y, 0 < deg W y → 0 < f y ∧ g y ≤ log (f y)) :
    0 < step W f x ∧ log (deg W x) + trans W g x ≤ log (step W f x) := by
  have hex : ∃ y, 0 < W.w x y := by
    by_contra h
    have h₀ : avg (W.w x) ≤ avg (fun _ : V => (0 : ℝ)) :=
      avg_mono fun y => le_of_not_gt fun h' => h ⟨y, h'⟩
    rw [avg_const] at h₀
    exact hd.not_ge h₀
  obtain ⟨z, hz⟩ := hex
  have hs : 0 < step W f x := by
    refine avg_pos_at (f := fun y => W.w x y * f y) ?_
      (mul_pos hz (hfg z (neighbor_deg_pos W hz)).1)
    intro y
    rcases (W.lo x y).eq_or_lt with hw | hw
    · rw [← hw, zero_mul]
    · exact (mul_pos hw (hfg y (neighbor_deg_pos W hw)).1).le
  refine ⟨hs, ?_⟩
  let m := step W f x / deg W x
  have hm : 0 < m := div_pos hs hd
  have ha : avg (fun y => m * (W.w x y * g y - W.w x y * log m)) ≤
      avg (fun y => W.w x y * f y - W.w x y * m) := by
    apply avg_mono
    intro y
    rcases (W.lo x y).eq_or_lt with hw | hw
    · simp [← hw]
    · obtain ⟨hy, hg⟩ := hfg y (neighbor_deg_pos W hw)
      have h := (mul_le_mul_of_nonneg_left (sub_le_sub hg (le_refl (log m))) hm.le).trans
        (log_tangent hm hy)
      linarith only [mul_le_mul_of_nonneg_left h hw.le]
  rw [avg_mul, avg_sub, avg_mul_right (W.w x) (log m), avg_sub,
    avg_mul_right (W.w x) m] at ha
  change m * (step W g x - deg W x * log m) ≤ step W f x - deg W x * m at ha
  rw [show deg W x * m = step W f x from mul_div_cancel₀ _ hd.ne',
    sub_self, ← mul_zero m] at ha
  have hb := le_of_mul_le_mul_left ha hm
  dsimp [m] at hb
  rw [log_div hs.ne' hd.ne'] at hb
  rw [trans, ite_eq_right hd.ne', add_comm, ← le_sub_iff_add_le, div_le_iff₀ hd]
  linarith only [hb]

/-- With the test fixed, its logarithm travels unchanged through the
stationary transitions. The remaining terms depend only on the spine. -/
theorem tiltedRoot_bound (W : Host V) (s : Spine) (f : V → ℝ) (hf : ∀ y, 0 < f y)
    (x : V) (hd : 0 < deg W x) :
    0 < tiltedRoot W s f x ∧
      spineLog W s x + chain W (len s) (fun y => log (f y)) x ≤
        log (tiltedRoot W s f x) := by
  induction s generalizing x with
  | link t u =>
    obtain ⟨hs, h⟩ := tilt_step W x hd (fun y => root W u y * f y)
      (fun y => log (root W u y) + log (f y)) (by
        intro y hy
        have hu := root_pos W u y hy
        exact ⟨mul_pos hu (hf y), (log_mul hu.ne' (hf y).ne').symm.le⟩)
    rw [trans_add] at h
    have ht := root_pos W t x hd
    rw [tiltedRoot_link, log_mul ht.ne' hs.ne']
    refine ⟨mul_pos ht hs, ?_⟩
    simp only [spineLog, len, chain]
    linarith only [h]
  | extend t s ih =>
    obtain ⟨hs, h⟩ := tilt_step W x hd (tiltedRoot W s f)
      (fun y => spineLog W s y + chain W (len s) (fun z => log (f z)) y) ih
    rw [trans_add] at h
    have ht := root_pos W t x hd
    rw [tiltedRoot_extend, log_mul ht.ne' hs.ne']
    refine ⟨mul_pos ht hs, ?_⟩
    simp only [spineLog, len, chain]
    linarith only [h]

/-- Stationarity counts every traversed edge exactly once. -/
theorem spineLog_stat (W : Host V) (s : Spine) :
    ((len s + extra s : ℕ) : ℝ) * stat W (fun x => log (deg W x)) ≤
      stat W (spineLog W s) := by
  have htree (t : Tree) :
      (edges t : ℝ) * stat W (fun x => log (deg W x)) ≤
        stat W (fun x => log (root W t x)) := tree_entropy W t
  induction s with
  | link t u =>
    change _ ≤ stat W (fun x => log (root W t x) + log (deg W x) +
      trans W (fun y => log (root W u y)) x)
    rw [stat_add, stat_add, stat_trans]
    simp only [len, extra, Nat.cast_add, Nat.cast_one]
    linarith only [htree t, htree u]
  | extend t s ih =>
    change _ ≤ stat W (fun x => log (root W t x) + log (deg W x) +
      trans W (spineLog W s) x)
    rw [stat_add, stat_add, stat_trans]
    simp only [len, extra, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith only [htree t, ih]

/-- A test may depend jointly on both endpoints. In the pointwise step we
freeze its first argument, then average that initial vertex only once. -/
theorem tilt_entropy (W : Host V) (s : Spine) (φ : V → V → ℝ) (hφ : ∀ x y, 0 < φ x y)
    (hp : 0 < p W) :
    p W ^ (len s + extra s) *
      (p W + ((len s + extra s - 1 : ℕ) : ℝ) *
        (stat W (fun x => log (deg W x)) - p W * log (p W)) +
        stat W (fun x => chain W (len s) (fun y => log (φ x y)) x)) ≤
      p W * (avg fun x => avg fun y => kernel W s x y * φ x y) := by
  let f := fun x => tiltedRoot W s (φ x) x
  let g := fun x => chain W (len s) (fun y => log (φ x y)) x
  let k := len s + extra s - 1
  have hk : len s + extra s = k + 1 := by
    have hl := len_pos s
    dsimp [k]
    omega
  have hf (x : V) : 0 ≤ f x :=
    avg_nonneg fun y => mul_nonneg (kernel_lo W s x y) (hφ x y).le
  have hs (x : V) (hx : 0 < deg W x) : 0 < f x :=
    (tiltedRoot_bound W s (φ x) (hφ x) x hx).1
  have he : ((k : ℝ) + 1) * stat W (fun x => log (deg W x)) + stat W g ≤
      stat W (fun x => log (f x)) := by
    have h := spineLog_stat W s
    rw [hk, Nat.cast_add, Nat.cast_one] at h
    refine le_trans (add_le_add_left h _) ?_
    rw [← stat_add]
    apply avg_mono
    intro x
    rcases (deg_lo W x).eq_or_lt with hd | hd
    · simp only [← hd, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (tiltedRoot_bound W s (φ x) (hφ x) x hd).2 hd.le
  rw [hk, Nat.add_sub_cancel, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (tilt_change W k hp f g hf hs he) hp.le

/-- Dropping the nonnegative entropy correction gives the basic test bound. -/
theorem tilt (W : Host V) (s : Spine) (φ : V → V → ℝ) (hφ : ∀ x y, 0 < φ x y)
    (hp : 0 < p W) :
    p W ^ (len s + extra s) *
      (p W + stat W (fun x => chain W (len s) (fun y => log (φ x y)) x)) ≤
      p W * (avg fun x => avg fun y => kernel W s x y * φ x y) := by
  refine le_trans ?_ (tilt_entropy W s φ hφ hp)
  apply mul_le_mul_of_nonneg_left _ (pow_pos hp _).le
  apply add_le_add_left
  apply le_add_of_nonneg_right
  apply mul_nonneg (Nat.cast_nonneg _)
  have hv : 0 ≤ variance W := energy_nonneg _
  unfold stat
  linarith only [degree_entropy_gap W hp, hv]

end
end Theta
