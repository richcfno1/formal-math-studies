import Budget

/-! Reflection cancels cubic terms without requiring a symmetric prior. -/
open Set
noncomputable section
namespace Moment

def twin (W : Window) (x : ℝ) := W.b-W.a-x

def EvenOn (W : Window) (f : ℝ → ℝ) := ∀ x, f (twin W x) = f x

def reflect (W : Window) (P : ℝ → ℝ) (x : ℝ) := (P x + P (twin W x))/2

def centerSkew (W : Window) :=
  W.b-W.a-(W.b-W.a)*slack W/(2*W.v)

def clipped (W : Window) := max (left W) (min (right W) (centerSkew W))

variable {W : Window} {P : ℝ → ℝ} {z y : ℝ} {M N : Law}

theorem twin_in {x : ℝ} (hx : x ∈ Icc (-W.a) W.b) :
    twin W x ∈ Icc (-W.a) W.b := by
  unfold twin
  constructor <;> linarith [hx.1,hx.2]

theorem reflect_same (h : Fits W M) (g : Fits W N) (hp : cubic P) :
    avg M (reflect W P) = avg N (reflect W P) := by
  obtain ⟨A,B,C,D,he⟩ := hp
  let s := W.b-W.a
  have eq (x : ℝ) : reflect W P x =
      (A+(B*s+C*s^2+D*s^3)/2)+(-(C*s+3*D*s^2/2))*x+(C+3*D*s/2)*x^2+0*x^3 := by
    unfold reflect twin s
    rw [he,he]
    ring
  rw [cubic_eval (slice_of_fit h) _ _ _ _ eq,cubic_eval (slice_of_fit g) _ _ _ _ eq]
  simp

theorem balance_in (W : Window) : W.b-W.a ∈ band W := by
  constructor
  · unfold left
    linarith [(div_lt_iff₀ W.pa).mpr (show W.v < W.b*W.a by rw [mul_comm];exact W.room)]
  · unfold right
    exact sub_le_sub_left ((div_le_iff₀ W.pb).mpr W.room.le) _

theorem clipped_in (W : Window) : clipped W ∈ band W :=
  ⟨le_max_left _ _,max_le (separated W).le (min_le_left _ _)⟩

theorem mid_offset (W : Window) (z : ℝ) :
    (2*mid W z-(W.b-W.a))*slack W = 2*W.v*(centerSkew W-z) := by
  unfold centerSkew
  have hv := W.pv
  field_simp
  linear_combination 2 * mid_eq W z

theorem clip_cases (W : Window) :
    2*mid W (clipped W) = W.b-W.a ∨
    (2*mid W (clipped W) < W.b-W.a ∧ clipped W = left W) ∨
    (W.b-W.a < 2*mid W (clipped W) ∧ clipped W = right W) := by
  have h := mid_offset W (clipped W)
  rcases lt_trichotomy (2*mid W (clipped W)) (W.b-W.a) with hl|hl|hl
  · right;left
    refine ⟨hl,?_⟩
    have h' := mul_neg_of_neg_of_pos (sub_neg.mpr hl) (slack_pos W)
    rw [h] at h'
    have hs := sub_neg.mp (neg_of_mul_neg_right h' (by linarith [W.pv]))
    unfold clipped at *
    apply max_eq_left
    by_contra! hh
    rw [max_eq_right hh.le] at hs
    exact (min_le_right _ _).not_gt hs
  · exact .inl hl
  right;right
  refine ⟨hl,?_⟩
  have h' := mul_pos (sub_pos.mpr hl) (slack_pos W)
  rw [h] at h'
  have hs := sub_pos.mp (pos_of_mul_pos_right h' (by linarith [W.pv]))
  have hu : right W ≤ centerSkew W := by
    by_contra! hn
    unfold clipped at hs
    rw [min_eq_right hn.le] at hs
    exact (le_max_right _ _).not_gt hs
  unfold clipped
  rw [min_eq_left hu,max_eq_right (separated W).le]

end Moment
