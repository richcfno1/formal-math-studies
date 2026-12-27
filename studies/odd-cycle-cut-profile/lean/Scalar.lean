import Measure

/-!
# A two-block inequality with missing edges

The minority colors in neighboring classes may agree or differ.
The four estimates are obtained by charging each of the two colors'
missing edges from either endpoint, independently.
-/

namespace OddCut

structure Block (L a b s t x y E : ℝ) : Prop where
  low : 0 ≤ L
  sx : 0 ≤ s
  sy : 0 ≤ t
  left : L + s + t ≤ a
  right : L + s + t ≤ b
  xlo : 0 ≤ x
  xhi : x ≤ a
  ylo : 0 ≤ y
  yhi : y ≤ b
  row : x * (y-s) + (a-x) * (b-y-s) ≤ E
  col : y * (x-t) + (b-y) * (a-x-t) ≤ E
  cross : x * (y-s) + (b-y) * (a-x-t) ≤ E
  other : y * (x-t) + (a-x) * (b-y-s) ≤ E

variable {L a b s t x y E : ℝ}

theorem flip (h : Block L a b s t x y E) : Block L b a t s y x E :=
  ⟨h.low, h.sy, h.sx, by linarith [h.right], by linarith [h.left],
    h.ylo,h.yhi,h.xlo,h.xhi,h.col,h.row,h.other,h.cross⟩

/-- Relative to the complete join, take the cheaper endpoint's deficit. -/
theorem oriented (h : Block L a b s t x y E) (hab : b ≤ a) :
    L * a + (a-2*x)*(b-2*y) ≤ 2*E := by
  have ha : 0 ≤ a := h.xlo.trans h.xhi
  have h1 := mul_le_mul_of_nonneg_left h.right ha
  have h2 := mul_le_mul_of_nonneg_right hab h.sy
  linarith [h.row, h.col]

theorem product_bound (h : Block L a b s t x y E) :
    L * a + (a-2*x)*(b-2*y) ≤ 2*E ∧ L * b + (a-2*x)*(b-2*y) ≤ 2*E := by
  rcases le_total b a with hba | hab
  · have he := oriented h hba
    exact ⟨he, by linarith [mul_le_mul_of_nonneg_left hba h.low]⟩
  · have he := oriented (flip h) hab
    constructor <;> linarith [mul_le_mul_of_nonneg_left hab h.low]

/-- If x is a minority, the edge loss pays for its full mass at rate L.
For the opposite orientation only the mixed estimate is used. -/
theorem minority_bound (h : Block L a b s t x y E) (hx : 2*x ≤ a) :
    L*x ≤ E := by
  by_cases hy : 2*y ≤ b
  · linarith [(product_bound h).1, mul_le_mul_of_nonneg_left hx h.low,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hz := sub_nonneg.mpr h.yhi
  rcases le_total x (b-y) with hxy | hyx
  · have h1 := mul_le_mul_of_nonneg_left h.left hz
    have h2 := mul_le_mul_of_nonneg_right hxy h.sx
    have h3 := mul_le_mul_of_nonneg_left (le_of_not_ge hy) h.xlo
    have h4 := mul_le_mul_of_nonneg_right hxy h.low
    linarith [h.cross]
  · have h1 := mul_le_mul_of_nonneg_left h.right h.xlo
    have h2 := mul_le_mul_of_nonneg_right hyx h.sy
    have h3 := mul_le_mul_of_nonneg_left hx hz
    linarith [h.cross]

/-- The sum of the two mismatch penalties and the product of the
imbalances offsets at least one square of the baseline. -/
theorem imbalance (h : Block L a b s t x y E) (hx : 2*x ≤ a) (hy : 2*y ≤ b) :
    L^2 ≤ (a-2*x)*(b-2*y) + 2*L*(x+y) := by
  have ha : L ≤ a := by linarith [h.left,h.sx,h.sy]
  have hb : L ≤ b := by linarith [h.right,h.sx,h.sy]
  by_cases hm : 2*(x+y) ≤ L
  · have he := mul_le_mul (show L - 2*x ≤ a - 2*x by linarith)
        (show L - 2*y ≤ b - 2*y by linarith) (show 0 ≤ L - 2*y by linarith [h.xlo])
        (sub_nonneg.mpr hx)
    linarith [mul_nonneg h.xlo h.ylo]
  · linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left (le_of_not_ge hm) h.low]

theorem conflict_bound (h : Block L a b s t x y E) (hx : 2*x ≤ a) (hy : 2*y ≤ b) :
    L^2 + L*a ≤ 2*(E+L*x+L*y) ∧ L^2 + L*b ≤ 2*(E+L*x+L*y) := by
  obtain ⟨h1,h2⟩ := product_bound h
  constructor <;> linarith [imbalance h hx hy]

end OddCut
