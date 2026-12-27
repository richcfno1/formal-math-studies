import Spine

/-! Midpoint projection from even theta graphs to a decorated path. -/

namespace Theta
noncomputable section

variable {V : Type} [Fintype V]

def evenTheta (W : Host V) (a b : ℕ) (L : List ℕ) :=
  theta W ((a :: b :: L).map (fun k => 2 * k))

theorem path_test (W : Host V) (n : ℕ) (f : V → ℝ) (x : V) :
    (avg fun y => path W n x y * f y) = walk W (n + 1) f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (avg fun y => (avg fun z => W.w x z * path W n z y) * f y) =
      avg fun z => W.w x z * walk W (n + 1) f z
    simp only [← avg_mul_right]
    rw [avg_swap]
    simp only [mul_assoc, avg_mul, ih]

theorem path_symm (W : Host V) (n : ℕ) (x y : V) :
    path W n x y = path W n y x := by
  induction n generalizing x with
  | zero => exact W.symm x y
  | succ n ih =>
    change (avg fun z => W.w x z * path W n z y) = walk W (n + 1) (fun z => W.w z x) y
    rw [← path_test]
    apply congrArg avg
    funext z
    rw [ih, W.symm, mul_comm]

theorem walk_stack (W : Host V) (n m : ℕ) (f : V → ℝ) :
    walk W n (walk W m f) = walk W (n + m) f := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk, ih, Nat.succ_add, walk]

theorem path_mid (W : Host V) (k : ℕ) (hk : 0 < k) (x y : V) :
    path W (2 * k - 1) x y = avg fun z => path W (k - 1) x z * path W (k - 1) y z := by
  simp only [path_symm W (k - 1) y]
  rw [path_test]
  change _ = walk W (k - 1 + 1) (walk W (k - 1) (fun z => W.w z y)) x
  rw [walk_stack, show (k - 1 + 1) + (k - 1) = 2 * k - 1 by omega]
  rfl

def arm : ℕ → Tree
  | 0 => .point
  | k + 1 => .edge (arm k)

def bunch : List ℕ → Tree
  | [] => .point
  | k :: L => .fork (arm k) (bunch L)

theorem arm_edges (k : ℕ) : edges (arm k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arm, edges, ih]

theorem bunch_edges (L : List ℕ) : edges (bunch L) = L.sum := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [bunch, edges, arm_edges, ih, List.sum_cons]

theorem arm_walk (W : Host V) (k : ℕ) : root W (arm k) = walk W k (fun _ => 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arm, root, walk, ih]

theorem arm_avg (W : Host V) (k : ℕ) (hk : 0 < k) (x : V) :
    (avg fun z => path W (k - 1) x z) = root W (arm k) x := by
  simpa only [mul_one, arm_walk, Nat.sub_add_cancel hk] using
    path_test W (k - 1) (fun _ => 1) x

/-- Attach a decoration to the initial vertex of a path of b+1 edges. -/
def tailSpine (t : Tree) : ℕ → Spine
  | 0 => .link t .point
  | b + 1 => .extend t (tailSpine .point b)

/-- Prepend a bare path of a edges to a decorated path. -/
def prependSpine (s : Spine) : ℕ → Spine
  | 0 => s
  | a + 1 => .extend .point (prependSpine s a)

theorem tail_stats (t : Tree) (b : ℕ) :
    len (tailSpine t b) = b + 1 ∧ extra (tailSpine t b) = edges t := by
  induction b generalizing t with
  | zero => simp [tailSpine, len, extra, edges]
  | succ b ih => simp [tailSpine, len, extra, (ih .point).1, (ih .point).2, edges]

theorem prepend_stats (s : Spine) (a : ℕ) :
    len (prependSpine s a) = a + len s ∧ extra (prependSpine s a) = extra s := by
  induction a with
  | zero => simp [prependSpine]
  | succ a ih => simp [prependSpine, len, extra, ih.1, ih.2, edges, Nat.succ_add]

theorem tail_kernel (W : Host V) (t : Tree) (b : ℕ) (x y : V) :
    kernel W (tailSpine t b) x y = root W t x * path W b x y := by
  induction b generalizing t x with
  | zero => simp [tailSpine, kernel, root, path, walk]
  | succ b ih => simp only [tailSpine, kernel, ih, root, one_mul]; rfl

theorem prepend_kernel (W : Host V) (s : Spine) (a : ℕ) (x y : V) :
    kernel W (prependSpine s a) x y = walk W a (fun z => kernel W s z y) x := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => simp only [prependSpine, kernel, ih, root, one_mul]; rfl

/-- The two endpoints are weighted by the same function. -/
def paired (W : Host V) (L : List ℕ) (f : V → ℝ) :=
  avg fun x => avg fun y =>
    f x * f y * (L.map fun k => path W (2 * k - 1) x y).prod

/-- Open one path at its midpoint. -/
theorem paired_cons (W : Host V) (k : ℕ) (L : List ℕ) (f : V → ℝ) (hk : 0 < k) :
    paired W (k :: L) f =
      avg fun z => paired W L (fun x => f x * path W (k - 1) x z) := by
  simp only [paired, List.map_cons, List.prod_cons, path_mid W k hk]
  conv_rhs => rw [avg_swap]
  apply congrArg avg
  funext x
  conv_rhs => rw [avg_swap]
  apply congrArg avg
  funext y
  rw [← avg_mul_right, ← avg_mul]
  apply congrArg avg
  funext z
  ring

/-- Forgetting a midpoint keeps the square of the conditional mean. -/
theorem paired_project (W : Host V) (L : List ℕ) (f : V → ℝ) (hL : ∀ k ∈ L, 0 < k)
    [Nonempty V] :
    (avg fun x => f x * root W (bunch L) x) ^ 2 ≤ paired W L f := by
  induction L generalizing f with
  | nil => simp only [bunch, root, mul_one, paired, List.map_nil, List.prod_nil,
      avg_mul, avg_mul_right, pow_two]; exact le_rfl
  | cons k L ih =>
    obtain ⟨hk, hL⟩ := List.forall_mem_cons.mp hL
    rw [paired_cons W k L f hk]
    have he : (avg fun x => f x * root W (bunch (k :: L)) x) =
        avg fun z => avg fun x => (f x * path W (k - 1) x z) * root W (bunch L) x := by
      conv_rhs => rw [avg_swap]
      simp only [bunch, root, avg_mul_right, avg_mul, arm_avg W k hk, mul_assoc]
    rw [he]
    refine (avg_sq _).trans ?_
    exact avg_mono fun z => ih (fun x => f x * path W (k - 1) x z) hL

theorem folded_kernel (W : Host V) (a b : ℕ) (L : List ℕ) (ha : 0 < a) (z w : V) :
    kernel W (prependSpine (tailSpine (bunch L) (b - 1)) a) z w =
      avg fun x => (path W (a - 1) x z * path W (b - 1) x w) * root W (bunch L) x := by
  rw [prepend_kernel]
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel ha]
  rw [← path_test]
  apply congrArg avg
  funext x
  rw [tail_kernel, path_symm W (a - 1)]
  ring

/-- Keep the midpoints of two distinguished branches and average out all others. -/
theorem fold_theta [Nonempty V] (W : Host V) (a b : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k) :
    ∃ s : Spine, len s = a + b ∧ extra s = L.sum ∧ moment W s 2 ≤ evenTheta W a b L := by
  refine ⟨prependSpine (tailSpine (bunch L) (b - 1)) a, ?_, ?_, ?_⟩
  · rw [(prepend_stats _ _).1, (tail_stats _ _).1, Nat.sub_add_cancel hb]
  · rw [(prepend_stats _ _).2, (tail_stats _ _).2, bunch_edges]
  have h : evenTheta W a b L = paired W (a :: b :: L) (fun _ => 1) := by
    simp only [evenTheta, theta, paired, List.map_map, Function.comp_def, one_mul]
  rw [h, paired_cons W a _ _ ha]
  apply avg_mono
  intro z
  simp only [one_mul, paired_cons W b L _ hb]
  apply avg_mono
  intro w
  rw [folded_kernel W a b L ha]
  exact paired_project W L (fun x => path W (a - 1) x z * path W (b - 1) x w) hL

end
end Theta
