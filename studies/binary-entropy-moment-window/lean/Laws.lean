import Hermite

/-! Center the variable at its given mean. The window is [-a,b]. -/
open Finset Set
noncomputable section
namespace Moment

structure Window where
  a : ℝ
  b : ℝ
  v : ℝ
  pa : 0 < a
  pb : 0 < b
  pv : 0 < v
  room : v < a*b

def slack (W : Window) := W.a*W.b-W.v

def left (W : Window) := W.v/W.a-W.a
def right (W : Window) := W.b-W.v/W.b

def band (W : Window) := Icc (left W) (right W)

theorem slack_pos (W : Window) : 0 < slack W := sub_pos.mpr W.room

theorem separated (W : Window) : left W < right W := by
  unfold left right
  linarith [(div_lt_iff₀ W.pa).mpr (show W.v < W.b*W.a by rw [mul_comm];exact W.room),
    (div_lt_iff₀ W.pb).mpr W.room]

structure Law where
  I : Type
  finite : Fintype I
  w : I → ℝ
  x : I → ℝ

attribute [instance] Law.finite

def avg (M : Law) (f : ℝ → ℝ) := ∑ i, M.w i * f (M.x i)

def size (M : Law) := Fintype.card M.I

structure Fits (W : Window) (M : Law) : Prop where
  nn : ∀ i, 0 ≤ M.w i
  loc : ∀ i, M.x i ∈ Icc (-W.a) W.b
  mass : ∑ i, M.w i = 1
  one : avg M (fun x => x) = 0
  two : avg M (fun x => x^2) = W.v

structure Slice (W : Window) (z : ℝ) (M : Law)  : Prop extends Fits W M where
  three : avg M (fun x => x^3) = W.v*z

variable {W : Window} {z : ℝ} {M : Law} {f g : ℝ → ℝ}

theorem avg_add (M : Law) (f g : ℝ → ℝ) :
    avg M (fun x => f x + g x) = avg M f + avg M g := by simp [avg,mul_add,sum_add_distrib]

theorem avg_smul (M : Law) (c : ℝ) (f : ℝ → ℝ) :
    avg M (fun x => c * f x) = c * avg M f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mono (h : Fits W M) (hf : ∀ x ∈ Icc (-W.a) W.b, f x ≤ g x) :
    avg M f ≤ avg M g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf _ (h.loc i)) (h.nn i))

theorem avg_nn (h : Fits W M) (hf : ∀ x ∈ Icc (-W.a) W.b, 0 ≤ f x) :
    0 ≤ avg M f := sum_nonneg (fun i _ => mul_nonneg (h.nn i) (hf _ (h.loc i)))

theorem avg_zero (h : Fits W M) (hf : ∀ x ∈ Icc (-W.a) W.b, 0 ≤ f x) :
    avg M f = 0 ↔ ∀ i, 0 < M.w i → f (M.x i) = 0 := by
  rw [avg,sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h.nn i) (hf _ (h.loc i)))]
  constructor
  · intro he i hi
    exact (mul_eq_zero.mp (he i (mem_univ _))).resolve_left hi.ne'
  · intro he i _
    rcases (h.nn i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul]
    · rw [he i hi,mul_zero]

theorem cubic_eval (h : Slice W z M) (A B C D : ℝ)
    (hf : ∀ x, f x = A+B*x+C*x^2+D*x^3) :
    avg M f = A+C*W.v+D*(W.v*z) := by
  rw [funext hf,avg_add,avg_add,avg_add,avg_smul,avg_smul,avg_smul,h.one,h.two,h.three]
  simp [avg,← sum_mul,h.mass]

theorem slice_of_fit (h : Fits W M) :
    Slice W (avg M (fun x => x^3) / W.v) M :=
  ⟨h,(mul_div_cancel₀ _ W.pv.ne').symm⟩

theorem lower_moment (h : Slice W z M) (r : ℝ) :
    avg M (fun x => (x+W.a)*(x-r)^2) =
      W.a*r^2 + (W.a-2*r)*W.v + W.v*z := by
  simpa using cubic_eval (f := fun x => (x+W.a)*(x-r)^2) h
    (W.a*r^2) (r^2-2*W.a*r) (W.a-2*r) 1 (by intro x;ring)

theorem upper_moment (h : Slice W z M) (r : ℝ) :
    avg M (fun x => (W.b-x)*(x-r)^2) =
      W.b*r^2 + (W.b+2*r)*W.v - W.v*z := by
  simpa [sub_eq_add_neg] using cubic_eval (f := fun x => (W.b-x)*(x-r)^2) h
    (W.b*r^2) (-r^2-2*W.b*r) (W.b+2*r) (-1) (by intro x;ring)

theorem feasible_band (h : Slice W z M) : z ∈ band W := by
  have hl := avg_nn h.toFits (f := fun x => (x+W.a)*(x-W.v/W.a)^2)
    (fun x hx => mul_nonneg (by linarith [hx.1]) (sq_nonneg _))
  have hr := avg_nn h.toFits (f := fun x => (W.b-x)*(x-(-W.v/W.b))^2)
    (fun x hx => mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _))
  rw [lower_moment h] at hl
  rw [upper_moment h] at hr
  constructor
  · unfold left
    apply le_of_mul_le_mul_left _ W.pv
    have he := div_mul_cancel₀ W.v W.pa.ne'
    linear_combination hl + (W.v/W.a)*he
  · unfold right
    apply le_of_mul_le_mul_left _ W.pv
    have he := div_mul_cancel₀ W.v W.pb.ne'
    rw [neg_div] at hr
    linear_combination hr + (W.v/W.b)*he
end Moment
