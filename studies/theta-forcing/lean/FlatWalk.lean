import ThetaFold
import TreeEntropy

/-! Rigidity of a regular walk with equal positive entries at a prescribed time. -/

namespace Theta

variable {V : Type} [Fintype V]

/-- The walk has k+1 edges, with the same positive level on its support
when the density and c are positive. -/
def flat (W : Host V) (k : ℕ) (c : ℝ) :=
  ∀ x y, path W k x y = 0 ∨ path W k x y = c * p W ^ (k + 1)

theorem path_lo (W : Host V) (k : ℕ) (x y : V) : 0 ≤ path W k x y := by
  induction k generalizing x with
  | zero => exact W.lo x y
  | succ k ih => exact avg_nonneg fun z => mul_nonneg (W.lo x z) (ih z)

theorem regular_path_avg (W : Host V) (hr : ∀ x, deg W x = p W) (k : ℕ) (x : V) :
    avg (path W k x) = p W ^ (k + 1) := by
  have hw (n : ℕ) (y : V) : walk W n (fun _ => 1) y = p W ^ n := by
    induction n generalizing y with
    | zero => simp [walk]
    | succ n ih =>
      simp only [walk, step, ih, avg_mul_right, pow_succ]
      rw [show avg (W.w y) = p W from hr y, mul_comm]
  simpa only [mul_one, hw] using path_test W k (fun _ => 1) x

theorem path_row_step (W : Host V) (k : ℕ) (x : V) :
    step W (path W k x) = path W (k + 1) x := by
  funext y
  rw [path_symm W (k + 1)]
  change (avg fun z => W.w y z * path W k x z) = avg fun z => W.w y z * path W k z x
  apply congrArg avg
  funext z
  rw [path_symm W k x z]

/-- Move one step from one factor of the row energy to the other.
At length one the corresponding identity is the diagonal entry of a square. -/
theorem flat_preceding_energy (W : Host V) (hr : ∀ x, deg W x = p W)
    (k : ℕ) (c : ℝ) (hc : 0 < c) (h : flat W (k + 1) c) (u : V) :
    energy (path W k u) ≤ c * p W ^ (k + 2) * p W ^ k := by
  have hmax (y : V) : path W (k + 1) u y ≤ c * p W ^ (k + 2) := by
    rcases h u y with he | he
    · rw [he]; exact mul_nonneg hc.le (pow_nonneg (p_lo W) _)
    · exact he.le
  cases k with
  | zero =>
    have he : energy (path W 0 u) = path W 1 u u := by
      rw [← path_row_step W 0]
      simp only [energy, path, walk, step, pow_two]
    rw [he, pow_zero, mul_one]
    exact hmax u
  | succ k =>
    have he := adjoint W (path W k u) (path W (k + 1) u)
    rw [path_row_step, path_row_step] at he
    simp only [energy, pow_two, he]
    calc
      _ ≤ avg (fun y => path W k u y * (c * p W ^ (k + 1 + 2))) :=
        avg_mono fun y => mul_le_mul_of_nonneg_left (hmax y) (path_lo W k u y)
      _ = _ := by rw [avg_mul_right, regular_path_avg W hr, mul_comm]

variable [Nonempty V]

theorem path_follow (W : Host V) (k : ℕ) {x u : V} (hu : 0 < W.w x u) {y : V}
    (hy : 0 < path W k u y) : 0 < path W (k + 1) x y :=
  avg_pos_at (f := fun z => W.w x z * path W k z y)
    (fun z => mul_nonneg (W.lo x z) (path_lo W k z y)) (x := u) (mul_pos hu hy)

theorem regular_neighbor (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (u : V) : ∃ x, 0 < W.w x u := by
  by_contra h
  have he : deg W u ≤ avg (fun _ : V => (0 : ℝ)) := by
    apply avg_mono
    intro x
    rw [W.symm]
    exact le_of_not_gt fun hx => h ⟨x, hx⟩
  rw [hr, avg_const] at he
  exact hp.not_ge he

/-- The support reached after one more step contains every neighbor's
support. A flat terminal row and the preceding energy bound force the
two rows to agree after scaling. -/
theorem flat_neighbor (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (k : ℕ) (c : ℝ) (hc : 0 < c) (h : flat W (k + 1) c) {x u : V}
    (hu : 0 < W.w x u) (y : V) :
    path W (k + 1) x y = p W * path W k u y := by
  let a := path W (k + 1) x
  let b := path W k u
  let d := c * p W ^ (k + 2)
  have ha (z : V) : a z ^ 2 = d * a z := by
    change path W (k + 1) x z ^ 2 = d * path W (k + 1) x z
    rcases h x z with he | he <;> rw [he] <;> simp only [d, pow_two, mul_zero]
  have hab (z : V) : a z * b z = d * b z := by
    rcases (path_lo W k u z).eq_or_lt with hz | hz
    · have hb : b z = 0 := hz.symm
      rw [hb, mul_zero, mul_zero]
    · have hx : a z = d := (h x z).resolve_left (path_follow W k hu hz).ne'
      rw [hx]
  have he : energy (fun z => a z - p W * b z) ≤ 0 := by
    have ha' : avg a = p W ^ (k + 2) := regular_path_avg W hr _ _
    have hb' : avg b = p W ^ (k + 1) := regular_path_avg W hr _ _
    have hsq : p W ^ 2 * energy b ≤ p W ^ 2 * (d * p W ^ k) :=
      mul_le_mul_of_nonneg_left (flat_preceding_energy W hr k c hc h u)
        (pow_nonneg hp.le _)
    have expand (z : V) : (a z - p W * b z) ^ 2 =
        d * a z - (2 * p W) * (d * b z) + p W ^ 2 * b z ^ 2 := by
      rw [← ha, ← hab]
      ring
    unfold energy at hsq ⊢
    simp only [expand, avg_add, avg_sub, avg_mul, ha', hb']
    rw [pow_succ _ (k + 1), pow_succ _ k]
    linarith only [hsq]
  by_contra hne
  have ht : 0 < (a y - p W * b y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact he.not_gt (avg_pos_at (f := fun z => (a z - p W * b z) ^ 2)
    (fun _ => sq_nonneg _) (x := y) ht)

theorem flat_step (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (k : ℕ) (c : ℝ) (hc : 0 < c) (h : flat W (k + 1) c) : flat W k c := by
  intro u y
  obtain ⟨x, hu⟩ := regular_neighbor W hr hp u
  have he := flat_neighbor W hr hp k c hc h hu y
  rcases h x y with hz | hz
  · left
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hp.ne'
  · right
    apply mul_left_cancel₀ hp.ne'
    rw [← he, hz, pow_succ _ (k + 1)]
    ring

theorem flat_descend (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (k : ℕ) (c : ℝ) (hc : 0 < c) (h : flat W k c) (j : ℕ) (hj : j ≤ k) :
    flat W j c := by
  induction k, hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (flat_step W hr hp n c hc h)

end Theta
