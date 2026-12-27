import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The cross-ratio formula as a finite optimization problem -/
namespace Projective
open Finset
variable {I J K : Type}

/-- Parameters strictly inside the nontrivial range. -/
def Interior (a : ℝ) : Prop := 0 < a ∧ a < 1

def Positive (A : Matrix I J ℝ) : Prop := ∀ i j, 0 < A i j

/-- Polynomial slack for one oriented rectangle. -/
noncomputable def gap (A : Matrix I J ℝ) (a : ℝ) (i j : I) (k l : J) : ℝ :=
  (1+a)^2 * (A i l * A j k) - (1-a)^2 * (A i k * A j l)

/-- All cross ratios are at most `((1+a)/(1-a))²`. -/
def Cap (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  Positive A ∧ 0 ≤ a ∧ a < 1 ∧ ∀ i j k l, 0 ≤ gap A a i j k l

/-- Certificate of the exact Birkhoff coefficient. -/
def Exact (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  Cap A a ∧ ∃ i j k l, gap A a i j k l = 0

variable {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b : ℝ}

theorem interior_mul (ha : Interior a) (hb : Interior b) : Interior (a*b) :=
  ⟨mul_pos ha.1 hb.1, (mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2⟩

theorem pos_mul [Fintype J] [Nonempty J] (ha : Positive A) (hb : Positive B) :
    Positive (A * B) :=
  fun i k => sum_pos (fun j _ => mul_pos (ha i j) (hb j k)) univ_nonempty

theorem gap_lt (h : Positive A) (ha : 0 ≤ a) (hb : b < 1) (hab : a < b)
    (i j : I) (k l : J) : gap A a i j k l < gap A b i j k l := by
  unfold gap
  have hp : (1+a)^2 < (1+b)^2 := by nlinarith
  have hn : (1-b)^2 < (1-a)^2 := by nlinarith
  exact sub_lt_sub (mul_lt_mul_of_pos_right hp (mul_pos (h i l) (h j k)))
    (mul_lt_mul_of_pos_right hn (mul_pos (h i k) (h j l)))

theorem exact_le (h : Exact A a) (hb : Cap A b) : a ≤ b := by
  obtain ⟨i,j,k,l,he⟩ := h.2
  by_contra! e
  exact (gap_lt hb.1 hb.2.1 h.1.2.2.1 e i j k l).not_ge
    (he.le.trans (hb.2.2.2 i j k l))

theorem exact_unique (ha : Exact A a) (hb : Exact A b) : a = b :=
  (exact_le ha hb.1).antisymm (exact_le hb ha.1)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem exists_exact (h : Positive A) : ∃ a, Exact A a := by
  let f : I × I × J × J → ℝ :=
    fun p => A p.1 p.2.2.1 * A p.2.1 p.2.2.2 / (A p.1 p.2.2.2 * A p.2.1 p.2.2.1)
  obtain ⟨⟨i,j,k,l⟩,_,hm⟩ := exists_max_image univ f univ_nonempty
  let t := Real.sqrt (f (i,j,k,l))
  have h1 : 1 ≤ f (i,j,k,l) := by
    have e : f (i,i,k,k) = 1 := div_self (mul_pos (h i k) (h i k)).ne'
    exact e.ge.trans (hm _ (mem_univ _))
  have ht : 1 ≤ t := (Real.one_le_sqrt).mpr h1
  have he : t^2 = f (i,j,k,l) := Real.sq_sqrt (by linarith)
  let r := (t-1)/(t+1)
  have hd : 0 < t+1 := by linarith
  have hr : r < 1 := (div_lt_one hd).mpr (by linarith)
  have hsq : (1+r)^2 = (1-r)^2 * t^2 := by
    have hx : 1+r = (1-r)*t := by unfold r; field_simp; ring
    rw [hx, mul_pow]
  refine ⟨r, ⟨h, div_nonneg (by linarith) hd.le, hr, ?_⟩, i,j,k,l, ?_⟩
  · intro x y u v
    have e : A x u * A y v ≤ t^2 * (A x v * A y u) := by
      rw [he]
      exact (div_le_iff₀ (mul_pos (h x v) (h y u))).mp (hm (x,y,u,v) (mem_univ _))
    rw [gap, hsq, mul_assoc, sub_nonneg]
    exact mul_le_mul_of_nonneg_left e (sq_nonneg _)
  · have e : A i k * A j l = t^2 * (A i l * A j k) := by
      rw [he]
      exact (div_eq_iff (mul_pos (h i l) (h j k)).ne').mp rfl
    rw [gap, hsq, mul_assoc, ← e, sub_self]

/-- Birkhoff coefficient of a positive matrix, specified by the finite maximum.
The default outside the domain plays no role. -/
noncomputable def tau (A : Matrix I J ℝ) : ℝ := by
  classical
  exact if h : Positive A then Classical.choose (exists_exact h) else 0

theorem tau_exact (h : Positive A) : Exact A (tau A) := by
  unfold tau
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_exact h)

theorem tau_eq (ha : Cap A a) : tau A = a ↔ ∃ i j k l, gap A a i j k l = 0 := by
  constructor
  · intro e
    rw [← e]
    exact (tau_exact ha.1).2
  · intro e
    exact exact_unique (tau_exact ha.1) ⟨ha,e⟩

end Projective
