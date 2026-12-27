import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Real.Sqrt
/-! Sharp pointwise ambiguity from supporting lines and two-piece cones. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

def UnitI (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

def Sites (s : Finset ℕ) (x : ℕ → ℝ) : Prop := ∀ i ∈ s, UnitI (x i)

def Errors (s : Finset ℕ) (δ : ℕ → ℝ) : Prop := ∀ i ∈ s, 0 ≤ δ i

structure Shape (f : ℝ → ℝ) : Prop where
  lip : ∀ x y, UnitI x → UnitI y → f x - f y ≤ |x-y|
  chord : ∀ x t y, UnitI x → UnitI t → UnitI y → x < t → t < y →
    (f t-f x)*(y-t) ≤ (f y-f t)*(t-x)

def slopes (f : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  insert (-1) {a | ∃ x, UnitI x ∧ x < t ∧ a = (f t-f x)/(t-x)}

theorem Shape.support (hf : Shape f) (ht : UnitI t) :
    ∃ a : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ ∀ z, UnitI z → f t + a*(z-t) ≤ f z := by
  have hn : (-1 : ℝ) ∈ slopes f t := Set.mem_insert _ _
  have hu : 1 ∈ upperBounds (slopes f t) := by
    rintro a (rfl|⟨w,hw,hwt,rfl⟩)
    · norm_num
    rw [div_le_iff₀ (sub_pos.mpr hwt),one_mul]
    simpa [abs_of_pos (sub_pos.mpr hwt)] using hf.lip t w ht hw
  have hb : BddAbove (slopes f t) := ⟨1,hu⟩
  refine ⟨sSup (slopes f t),le_csSup hb hn,csSup_le ⟨_,hn⟩ hu,?_⟩
  intro w hw
  rcases lt_trichotomy w t with h|h|h
  · have h1 : (f t-f w)/(t-w) ≤ sSup (slopes f t) :=
      le_csSup hb (Or.inr ⟨w,hw,h,rfl⟩)
    rw [div_le_iff₀ (sub_pos.mpr h)] at h1
    linarith
  · subst w
    simp
  · have h1 : sSup (slopes f t) ≤ (f w-f t)/(w-t) := by
      apply csSup_le ⟨_,hn⟩
      rintro a (rfl|⟨r,hr,hrt,rfl⟩)
      · rw [le_div_iff₀ (sub_pos.mpr h)]
        have h2 := hf.lip t w ht hw
        rw [abs_of_neg (sub_neg.mpr h)] at h2
        linarith
      rw [div_le_div_iff₀ (sub_pos.mpr hrt) (sub_pos.mpr h)]
      exact hf.chord r t w hr ht hw hrt h
    rw [le_div_iff₀ (sub_pos.mpr h)] at h1
    linarith

theorem Shape.maximum (hf : Shape f) (hg : Shape g) :
    Shape (fun t => max (f t) (g t)) := by
  constructor
  · intro l r hl hr
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [hf.lip l r hl hr,le_max_left (f r) (g r)])
      (by linarith [hg.lip l r hl hr,le_max_right (f r) (g r)])
  intro l w r hl hw hr hlw hwr
  rcases le_total (f w) (g w) with h|h
  · rw [max_eq_right h]
    linarith [hg.chord l w r hl hw hr hlw hwr,
      mul_le_mul_of_nonneg_right (le_max_right (f l) (g l)) (sub_nonneg.mpr hwr.le),
      mul_le_mul_of_nonneg_right (le_max_right (f r) (g r)) (sub_nonneg.mpr hlw.le)]
  rw [max_eq_left h]
  linarith [hf.chord l w r hl hw hr hlw hwr,
    mul_le_mul_of_nonneg_right (le_max_left (f l) (g l)) (sub_nonneg.mpr hwr.le),
    mul_le_mul_of_nonneg_right (le_max_left (f r) (g r)) (sub_nonneg.mpr hlw.le)]

theorem line (t z : ℝ) (ha : -1 ≤ a) (ha' : a ≤ 1) :
    Shape (fun w => z+a*(w-t)) := by
  constructor
  · intro l r _ _
    rcases le_total r l with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith
  intro l w r _ _ _ _ _
  exact le_of_eq (by ring)

def cone (t w : ℝ) := |w-t|

def raised (t z a w : ℝ) := max (cone t w) (z+a*(w-t))

theorem shape_cone (t : ℝ) : Shape (cone t) := by
  have h := (line t 0 (a:=1) (by norm_num) le_rfl).maximum
    (line t 0 (a:=-1) le_rfl (by norm_num))
  change Shape (fun w => |w-t|)
  simpa [abs_eq_max_neg] using h

theorem shape_raised (t z : ℝ) (ha : -1 ≤ a) (ha' : a ≤ 1) :
    Shape (raised t z a) :=
  (shape_cone t).maximum (line t z ha ha')

def risk (x δ t a : ℝ) : ℝ := δ + (|x-t|-(2*a-1)*(x-t))/2

theorem risk_left {w r : ℝ} (h : w ≤ t) : risk w r t a = r + a*(t-w) := by
  rw [risk,abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem risk_right {w r : ℝ} (h : t ≤ w) : risk w r t a = r + (1-a)*(w-t) := by
  rw [risk,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem risk_nonneg {w r : ℝ} (ha : UnitI a) : r ≤ risk w r t a := by
  rcases le_total w t with h|h
  · rw [risk_left h]
    exact le_add_of_nonneg_right (mul_nonneg ha.1 (sub_nonneg.mpr h))
  rw [risk_right h]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr h))

end
end Recovery
