import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform finite hosts and the rooted tree operations. -/

namespace Theta
noncomputable section

def avg {V : Type} [Fintype V] (f : V → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card V

def energy {V : Type} [Fintype V] (f : V → ℝ) : ℝ := avg fun x => f x ^ 2

structure Host (V : Type) where
  w : V → V → ℝ
  symm : ∀ x y, w x y = w y x
  lo : ∀ x y, 0 ≤ w x y
  hi : ∀ x y, w x y ≤ 1

inductive Tree
  | point
  | edge (t : Tree)
  | fork (t u : Tree)

def edges : Tree → ℕ
  | .point => 0
  | .edge t => edges t + 1
  | .fork t u => edges t + edges u

variable {V : Type} [Fintype V]

def step (W : Host V) (f : V → ℝ) (x : V) := avg fun y => W.w x y * f y

def walk (W : Host V) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, f => f
  | n+1, f => step W (walk W n f)

def deg (W : Host V) (x : V) := avg (W.w x)

def p (W : Host V) := avg (deg W)

def variance (W : Host V) := energy (fun x => deg W x - p W)

def root (W : Host V) : Tree → (V → ℝ)
  | .point => fun _ => 1
  | .edge t => step W (root W t)
  | .fork t u => fun x => root W t x * root W u x

/-- Path of n+1 edges with both ends prescribed. -/
def path (W : Host V) (n : ℕ) (x y : V) := walk W n (fun z => W.w z y) x

/-- Input lengths count edges, with a common pair of endpoints. -/
def theta (W : Host V) (L : List ℕ) :=
  avg fun x => avg fun y => (L.map fun k => path W (k - 1) x y).prod

def cut (W : Host V) (s t : V → ℝ) := avg fun x => s x * (step W t x - p W * avg t)

theorem avg_add (f g : V → ℝ) :
    (avg fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (f g : V → ℝ) :
    (avg fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (a : ℝ) (f : V → ℝ) :
    (avg fun x => a * f x) = a * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_mul_right (f : V → ℝ) (a : ℝ) :
    (avg fun x => f x * a) = avg f * a := by
  simp only [avg, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem avg_const (V : Type) [Fintype V] [Nonempty V] (a : ℝ) :
    (avg fun _ : V => a) = a := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem avg_swap {U : Type} [Fintype U] (f : V → U → ℝ) :
    (avg fun x => avg fun y => f x y) = avg fun y => avg fun x => f x y := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

theorem avg_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avg_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem energy_nonneg (f : V → ℝ) : 0 ≤ energy f :=
  avg_nonneg fun _ => sq_nonneg _

theorem avg_cs (f g : V → ℝ) :
    (avg fun x => f x * g x)^2 ≤ energy f * energy g := by
  unfold energy avg
  rw [div_pow, div_mul_div_comm, sq (Fintype.card V : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (by positivity)

theorem adjoint (W : Host V) (f g : V → ℝ) :
    (avg fun x => step W f x * g x) = avg fun x => f x * step W g x := by
  simp only [step, ← avg_mul_right, ← avg_mul]
  rw [avg_swap]
  apply congrArg avg
  funext x
  apply congrArg avg
  funext y
  rw [W.symm]
  ring

theorem deg_lo (W : Host V) (x : V) : 0 ≤ deg W x := avg_nonneg (W.lo x)

theorem p_lo (W : Host V) : 0 ≤ p W := avg_nonneg (deg_lo W)

theorem root_lo (W : Host V) (t : Tree) (x : V) : 0 ≤ root W t x := by
  induction t generalizing x with
  | point => exact zero_le_one
  | edge t ih => exact avg_nonneg fun y => mul_nonneg (W.lo x y) (ih y)
  | fork t u ih jh => exact mul_nonneg (ih x) (jh x)

variable [Nonempty V]

theorem avg_sq (f : V → ℝ) : avg f ^ 2 ≤ energy f := by
  simpa only [mul_one, energy, one_pow, avg_const] using avg_cs f (fun _ => 1)

theorem deg_hi (W : Host V) (x : V) : deg W x ≤ 1 :=
  (avg_mono (W.hi x)).trans_eq (avg_const V 1)

theorem p_hi (W : Host V) : p W ≤ 1 :=
  (avg_mono (deg_hi W)).trans_eq (avg_const V 1)

theorem root_hi (W : Host V) (t : Tree) (x : V) : root W t x ≤ 1 := by
  induction t generalizing x with
  | point => exact le_rfl
  | edge t ih =>
    exact le_trans (avg_mono fun y => mul_le_of_le_one_right (W.lo x y) (ih y)) (deg_hi W x)
  | fork t u ih jh =>
    exact le_trans (mul_le_of_le_one_right (root_lo W t x) (jh x)) (ih x)

end
end Theta
