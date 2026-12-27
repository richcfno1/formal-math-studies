import Spine

/-!
Extra marked vertices on a decorated spine.

Each pin supplies a coordinate of the assignment. Forks and successive spine
pieces use disjoint coordinates. The normalized equality weight at a pin
integrates to one, so marginalizing all coordinates recovers the original
two-endpoint kernel. Repeated pins at one vertex are allowed as weighted
expressions.
-/

namespace Theta
noncomputable section

inductive MarkTree
  | point
  | pin
  | edge (t : MarkTree)
  | fork (t u : MarkTree)

inductive MarkSpine
  | link (t u : MarkTree)
  | extend (t : MarkTree) (s : MarkSpine)

def forgetTree : MarkTree → Tree
  | .point => .point
  | .pin => .point
  | .edge t => .edge (forgetTree t)
  | .fork t u => .fork (forgetTree t) (forgetTree u)

def forgetSpine : MarkSpine → Spine
  | .link t u => .link (forgetTree t) (forgetTree u)
  | .extend t s => .extend (forgetTree t) (forgetSpine s)

/-- All assignments of host vertices to the pins in a rooted tree. -/
def TreeMarks (V : Type) : MarkTree → Type
  | .point => Unit
  | .pin => V
  | .edge t => TreeMarks V t
  | .fork t u => TreeMarks V t × TreeMarks V u

instance treeMarksFintype (V : Type) [Fintype V] : (t : MarkTree) → Fintype (TreeMarks V t)
  | .point => inferInstanceAs (Fintype Unit)
  | .pin => inferInstanceAs (Fintype V)
  | .edge t => treeMarksFintype V t
  | .fork t u => @instFintypeProd _ _ (treeMarksFintype V t) (treeMarksFintype V u)

instance treeMarksNonempty (V : Type) [Nonempty V] : (t : MarkTree) → Nonempty (TreeMarks V t)
  | .point => inferInstanceAs (Nonempty Unit)
  | .pin => inferInstanceAs (Nonempty V)
  | .edge t => treeMarksNonempty V t
  | .fork t u => @instNonemptyProd _ _ (treeMarksNonempty V t) (treeMarksNonempty V u)

/-- Endpoint images are supplied separately, outside this assignment type. -/
def Marks (V : Type) : MarkSpine → Type
  | .link t u => TreeMarks V t × TreeMarks V u
  | .extend t s => TreeMarks V t × Marks V s

instance marksFintype (V : Type) [Fintype V] : (s : MarkSpine) → Fintype (Marks V s)
  | .link t u => instFintypeProd (TreeMarks V t) (TreeMarks V u)
  | .extend t s => @instFintypeProd _ _ (treeMarksFintype V t) (marksFintype V s)

instance marksNonempty (V : Type) [Nonempty V] : (s : MarkSpine) → Nonempty (Marks V s)
  | .link t u => @instNonemptyProd _ _ (treeMarksNonempty V t) (treeMarksNonempty V u)
  | .extend t s => @instNonemptyProd _ _ (treeMarksNonempty V t) (marksNonempty V s)

variable {V : Type} [Fintype V]

open Classical in
/-- Relative to uniform measure, the point mass at x has weight |V| at x. -/
def pinWeight (x z : V) : ℝ := if x = z then Fintype.card V else 0

def markRoot (W : Host V) : (t : MarkTree) → V → TreeMarks V t → ℝ
  | .point, _, _ => 1
  | .pin, x, z => pinWeight x z
  | .edge t, x, z => avg fun y => W.w x y * markRoot W t y z
  | .fork t u, x, z => markRoot W t x z.1 * markRoot W u x z.2

def markKernel (W : Host V) : (s : MarkSpine) → V → V → Marks V s → ℝ
  | .link t u, x, y, z => markRoot W t x z.1 * (W.w x y * markRoot W u y z.2)
  | .extend t s, x, y, z =>
      markRoot W t x z.1 * avg (fun a => W.w x a * markKernel W s a y z.2)

/-- Glue r copies by sharing all the prescribed images across copies. -/
def markMoment (W : Host V) (s : MarkSpine) (r : ℕ) : ℝ :=
  avg fun x => avg fun y => avg fun z => markKernel W s x y z ^ r

theorem pinWeight_lo (x z : V) : 0 ≤ pinWeight x z := by
  unfold pinWeight
  split
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem markRoot_lo (W : Host V) (t : MarkTree) (x : V) (z : TreeMarks V t) :
    0 ≤ markRoot W t x z := by
  induction t generalizing x with
  | point => exact zero_le_one
  | pin => exact pinWeight_lo x z
  | edge t ih => exact avg_nonneg fun y => mul_nonneg (W.lo x y) (ih y z)
  | fork t u ih jh => exact mul_nonneg (ih x z.1) (jh x z.2)

theorem markKernel_lo (W : Host V) (s : MarkSpine) (x y : V) (z : Marks V s) :
    0 ≤ markKernel W s x y z := by
  induction s generalizing x with
  | link t u =>
    exact mul_nonneg (markRoot_lo W t x z.1) (mul_nonneg (W.lo x y) (markRoot_lo W u y z.2))
  | extend t s ih =>
    exact mul_nonneg (markRoot_lo W t x z.1)
      (avg_nonneg fun a => mul_nonneg (W.lo x a) (ih a z.2))

theorem avg_marks_prod {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    (avg fun z : A × B => f z.1 * g z.2) = avg f * avg g := by
  simp only [avg, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    Fintype.card_prod, Nat.cast_mul, mul_div_mul_comm]

variable [Nonempty V]

theorem pinWeight_avg (x : V) : avg (pinWeight x) = 1 := by
  classical
  simp only [avg, pinWeight, Fintype.sum_ite_eq]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem markRoot_avg (W : Host V) (t : MarkTree) (x : V) :
    avg (markRoot W t x) = root W (forgetTree t) x := by
  induction t generalizing x with
  | point => exact avg_const Unit 1
  | pin => exact pinWeight_avg x
  | edge t ih =>
    change (avg fun z : TreeMarks V t => avg fun y => W.w x y * markRoot W t y z) = _
    rw [avg_swap]
    simp only [avg_mul, ih, forgetTree, root, step]
  | fork t u ih jh =>
    exact (avg_marks_prod (markRoot W t x) (markRoot W u x)).trans
      (congrArg₂ (· * ·) (ih x) (jh x))

theorem markKernel_avg (W : Host V) (s : MarkSpine) (x y : V) :
    avg (markKernel W s x y) = kernel W (forgetSpine s) x y := by
  induction s generalizing x with
  | link t u =>
    refine (avg_marks_prod (markRoot W t x) (fun z => W.w x y * markRoot W u y z)).trans ?_
    rw [avg_mul, markRoot_avg, markRoot_avg, forgetSpine, kernel]
  | extend t s ih =>
    refine (avg_marks_prod (markRoot W t x)
      (fun z => avg fun a => W.w x a * markKernel W s a y z)).trans ?_
    rw [markRoot_avg, avg_swap]
    simp only [avg_mul, ih, forgetSpine, kernel]

/-- A pairwise comparison for nonnegative powers. It needs no upper bound
on the weights, which can exceed one at repeated pins. -/
theorem pin_power_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    a * b ^ r + a ^ r * b ≤ a ^ (r + 1) + b ^ (r + 1) := by
  rw [pow_succ, pow_succ]
  rcases le_total a b with h | h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ ha h r))]
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hb h r))]

/-- Jensen for the uniform average, by pairing each assignment with an
independent second assignment. This includes the constant power r = 0. -/
theorem avg_pin_power (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) (r : ℕ) :
    avg f ^ r ≤ avg (fun z => f z ^ r) := by
  induction r with
  | zero => simp only [pow_zero, avg_const, le_refl]
  | succ r ih =>
    rw [pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ih (avg_nonneg hf)) ?_
    have hp := avg_mono fun x => avg_mono fun y => pin_power_pair (hf x) (hf y) r
    simp only [avg_add, avg_mul, avg_mul_right, avg_const] at hp
    linarith only [hp]

/-- Gluing also along the pins can only increase the gluing moment. -/
theorem moment_le_markMoment (W : Host V) (s : MarkSpine) (r : ℕ) :
    moment W (forgetSpine s) r ≤ markMoment W s r := by
  apply avg_mono
  intro x
  apply avg_mono
  intro y
  rw [← markKernel_avg]
  exact avg_pin_power _ (markKernel_lo W s x y) r

end
end Theta
