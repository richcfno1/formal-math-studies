import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Basic

/-! # Lifting an inequality for monotone tests through finite fibers -/

namespace MeetProjection

variable {Ω L : Type} [Fintype Ω] [Fintype L] [DecidableEq L] [PartialOrder L]

/-- The mass on the fiber over a single label, extended by zero. -/
def slice (π : Ω → L) (r : Ω → ℝ) (a : L) (x : Ω) : ℝ :=
  if π x = a then r x else 0

omit [PartialOrder L] in
theorem sum_fibers (π : Ω → L) (r f : Ω → ℝ) :
    (∑ a, ∑ x, slice π r a x * f x) = ∑ x, r x * f x := by
  rw [Finset.sum_comm]
  simp [slice, ite_mul]

omit [PartialOrder L] in
theorem sum_labels (π : Ω → L) (r : Ω → ℝ) (g : L → ℝ) :
    (∑ a, (∑ x, slice π r a x) * g a) = ∑ x, r x * g (π x) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [slice, ite_mul]

/-- Monotone domination on the labels lifts to a test whose conditional means
are ordered on every comparable pair of fibers. Zero-mass fibers are allowed. -/
theorem lift_test (π : Ω → L) (r p f : Ω → ℝ)
    (hr : ∀ x, 0 ≤ r x) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hπ : ∀ g : L → ℝ, (∀ a, 0 ≤ g a) → Monotone g →
      (∑ x, r x * g (π x)) ≤ ∑ y, p y * g (π y))
    (hc : ∀ a b : L, a ≤ b →
      (∑ x, slice π r a x * f x) * (∑ y, slice π p b y) ≤
      (∑ x, slice π r a x) * ∑ y, slice π p b y * f y) :
    (∑ x, r x * f x) ≤ ∑ y, p y * f y := by
  classical
  have hr' (a : L) (x : Ω) : 0 ≤ slice π r a x := by
    unfold slice
    split
    · exact hr x
    · exact le_rfl
  have hp' (b : L) (y : Ω) : 0 ≤ slice π p b y := by
    unfold slice
    split
    · exact hp y
    · exact le_rfl
  let mass (a : L) := ∑ x, slice π r a x
  let total (a : L) := ∑ x, slice π r a x * f x
  have hm (a : L) : 0 ≤ mass a := Finset.sum_nonneg fun x _ => hr' a x
  -- Division in the reals assigns mean zero when the denominator is zero.
  let mean (a : L) := total a / mass a
  have hmean (a : L) : 0 ≤ mean a :=
    div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hr' a x) (hf x)) (hm a)
  let lower (b : L) := Finset.univ.filter fun a : L => a ≤ b
  have mem_lower (a b : L) : a ∈ lower b ↔ a ≤ b := by simp [lower]
  have inhabited (b : L) : (lower b).Nonempty := ⟨b, (mem_lower b b).2 le_rfl⟩
  let g (b : L) := (lower b).sup' (inhabited b) mean
  have hdom (a : L) : mean a ≤ g a :=
    Finset.le_sup' mean ((mem_lower a a).2 le_rfl)
  have hmono : Monotone g := by
    intro a b hab
    apply Finset.sup'_mono mean _ (inhabited a)
    intro c hc'
    exact (mem_lower c b).2 (((mem_lower c a).1 hc').trans hab)
  have hlo (a : L) : total a ≤ mass a * g a := by
    have heq : total a = mass a * mean a := by
      rcases (hm a).eq_or_lt with h | h
      · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hr' a x).1 h.symm
        rw [← h, zero_mul]
        exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
      · exact (mul_div_cancel₀ _ h.ne').symm
    exact heq.le.trans (mul_le_mul_of_nonneg_left (hdom a) (hm a))
  have hhi (b : L) :
      (∑ y, slice π p b y) * g b ≤ ∑ y, slice π p b y * f y := by
    obtain ⟨a, ha, hga⟩ := Finset.exists_mem_eq_sup' (inhabited b) mean
    change g b = mean a at hga
    rw [hga]
    rcases (hm a).eq_or_lt with h | h
    · simp only [mean, ← h, div_zero, mul_zero]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hp' b y) (hf y)
    · rw [mul_comm, show mean a = total a / mass a from rfl, div_mul_eq_mul_div,
          div_le_iff₀ h, mul_comm _ (mass a)]
      exact hc a b ((mem_lower a b).1 ha)
  calc
    _ = ∑ a, total a := (sum_fibers π r f).symm
    _ ≤ ∑ a, mass a * g a := Finset.sum_le_sum fun a _ => hlo a
    _ = ∑ x, r x * g (π x) := sum_labels π r g
    _ ≤ ∑ y, p y * g (π y) := hπ g (fun a => (hmean a).trans (hdom a)) hmono
    _ = ∑ b, (∑ y, slice π p b y) * g b := (sum_labels π p g).symm
    _ ≤ ∑ b, ∑ y, slice π p b y * f y := Finset.sum_le_sum fun b _ => hhi b
    _ = _ := sum_fibers π p f

end MeetProjection
