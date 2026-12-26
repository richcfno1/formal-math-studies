import Base

/-! A path with a rooted tree attached to each vertex, including both ends. -/

namespace Theta
noncomputable section

inductive Spine
  | link (t u : Tree)
  | extend (t : Tree) (s : Spine)

def len : Spine → ℕ
  | .link _ _ => 1
  | .extend _ s => len s + 1

def extra : Spine → ℕ
  | .link t u => edges t + edges u
  | .extend t s => edges t + extra s

def treeOf : Spine → Tree
  | .link t u => .fork t (.edge u)
  | .extend t s => .fork t (.edge (treeOf s))

variable {V : Type} [Fintype V]

def kernel (W : Host V) : Spine → V → V → ℝ
  | .link t u, x, y => root W t x * (W.w x y * root W u y)
  | .extend t s, x, y => root W t x * avg (fun z => W.w x z * kernel W s z y)

def moment (W : Host V) (s : Spine) (r : ℕ) :=
  avg fun x => avg fun y => kernel W s x y ^ r

theorem len_pos (s : Spine) : 1 ≤ len s := by
  cases s <;> simp [len]

theorem tree_edges (s : Spine) : edges (treeOf s) = len s + extra s := by
  induction s with
  | link t u => simp only [treeOf, edges, extra, len]; omega
  | extend t s ih => simp only [treeOf, edges, extra, len]; omega

theorem kernel_lo (W : Host V) (s : Spine) (x y : V) : 0 ≤ kernel W s x y := by
  induction s generalizing x with
  | link t u =>
    exact mul_nonneg (root_lo W t x) (mul_nonneg (W.lo x y) (root_lo W u y))
  | extend t s ih =>
    exact mul_nonneg (root_lo W t x) (avg_nonneg fun z => mul_nonneg (W.lo x z) (ih z))

theorem kernel_root (W : Host V) (s : Spine) (x : V) :
    (avg fun y => kernel W s x y) = root W (treeOf s) x := by
  induction s generalizing x with
  | link t u => simp only [kernel, avg_mul, treeOf, root, step]
  | extend t s ih =>
    simp only [kernel, treeOf, root, step, avg_mul]
    rw [avg_swap]
    simp only [avg_mul, ih]

end
end Theta
