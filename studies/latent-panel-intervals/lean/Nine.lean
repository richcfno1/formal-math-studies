import LogGraph

/-! One path yields a scalar interval plus three data-only tests. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

def safe (B : Box ι) (i j : ι) (w : ℝ) : Prop :=
  w ≤ 1/4 ∧ w ≤ B.b i * (1-B.a j) ∧ w ≤ B.b j * (1-B.a i)

def left (B : Box ι) (i j : ι) (w : ℝ) : ℝ :=
  max (max ((1-Real.sqrt (1-4*w))/2) (w / (w + (1-B.a i)*(1-B.a j))))
    (max (w / (1-B.a i)) (w / (1-B.a j)))

def right (B : Box ι) (i j : ι) (w : ℝ) : ℝ :=
  min (min ((1+Real.sqrt (1-4*w))/2) (B.b i * B.b j / (w + B.b i*B.b j)))
    (min (1-w/B.b i) (1-w/B.b j))

variable {B : Box ι} {p w : ℝ}

theorem parabola (p w : ℝ) :
    w ≤ p*(1-p) ↔ w ≤ 1/4 ∧ (1-Real.sqrt (1-4*w))/2 ≤ p ∧
      p ≤ (1+Real.sqrt (1-4*w))/2 := by
  constructor
  · intro h
    have h₁ := Real.le_sqrt_of_sq_le (show (2*p-1)^2 ≤ 1-4*w by linarith)
    have h₂ := Real.le_sqrt_of_sq_le (show (1-2*p)^2 ≤ 1-4*w by linarith)
    exact ⟨by nlinarith [sq_nonneg (2*p-1)], by linarith, by linarith⟩
  · rintro ⟨h,h₁,h₂⟩
    have hs := Real.sq_sqrt (show 0 ≤ 1-4*w by linarith)
    linarith [mul_nonneg (show 0 ≤ Real.sqrt (1-4*w) + (2*p-1) by linarith)
      (show 0 ≤ Real.sqrt (1-4*w) - (2*p-1) by linarith)]

theorem cap_expand (h : Regular B) (hp : Inside p) (i j : ι) :
    cap B p i * cap B p j =
    min (min (p*(1-p)) (min (B.b j*(1-p)) ((1-B.a j)*p)))
      (min (min (B.b i*(1-p)) (min (B.b i*B.b j*(1-p)/p) (B.b i*(1-B.a j))))
        (min ((1-B.a i)*p) (min (B.b j*(1-B.a i)) ((1-B.a i)*(1-B.a j)*p/(1-p))))) := by
  have hp₀ := hp.1
  have hp₁ := sub_pos.mpr hp.2
  have hi := h.roomR i
  have hi' := sub_pos.mpr (h.roomL i)
  have hj := raw_pos h hp j
  unfold raw at hj
  rw [cap,cap,mul_mul_mul_comm,sigma_sq hp,raw,raw,
    min_mul_of_nonneg _ _ hj.le,min_mul_of_nonneg _ _ hj.le]
  rw [mul_min_of_nonneg _ _ zero_le_one,mul_min_of_nonneg _ _ zero_le_one,
    mul_min_of_nonneg _ _ (div_pos hi hp₀).le,mul_min_of_nonneg _ _ (div_pos hi hp₀).le,
    mul_min_of_nonneg _ _ (div_pos hi' hp₁).le,mul_min_of_nonneg _ _ (div_pos hi' hp₁).le]
  simp only [mul_min_of_nonneg _ _ (mul_pos hp₀ hp₁).le]
  congr 1
  · congr 1
    · ring
    · congr 1 <;> field_simp
  · congr 1 <;> congr 1
    · field_simp
    · congr 1 <;> field_simp
    · field_simp
    · congr 1 <;> field_simp

theorem frac_low {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hp : Inside p) :
    w ≤ a*b*p/(1-p) ↔ w/(w+a*b) ≤ p := by
  rw [le_div_iff₀ (sub_pos.mpr hp.2),div_le_iff₀ (add_pos hw (mul_pos ha hb))]
  constructor <;> intro <;> linarith

theorem frac_high {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hp : Inside p) :
    w ≤ a*b*(1-p)/p ↔ p ≤ a*b/(w+a*b) := by
  rw [le_div_iff₀ hp.1,le_div_iff₀ (add_pos hw (mul_pos ha hb))]
  constructor <;> intro <;> linarith

theorem clip_left {a : ℝ} (ha : 0 < a) : w ≤ a*p ↔ w/a ≤ p := by
  rw [div_le_iff₀ ha,mul_comm]

theorem clip_right {a : ℝ} (ha : 0 < a) : w ≤ a*(1-p) ↔ p ≤ 1-w/a := by
  rw [le_sub_comm,div_le_iff₀ ha,mul_comm a]

theorem nine_iff (h : Regular B) (hp : Inside p) (i j : ι) (hw : 0 < w) :
    w ≤ cap B p i * cap B p j ↔
    safe B i j w ∧ left B i j w ≤ p ∧ p ≤ right B i j w := by
  rw [cap_expand h hp]
  simp only [safe,left,right,max_le_iff,le_min_iff]
  have ci := sub_pos.mpr (h.roomL i)
  have cj := sub_pos.mpr (h.roomL j)
  rw [parabola,frac_low ci cj hw hp,frac_high (h.roomR i) (h.roomR j) hw hp,
    clip_left ci,clip_left cj,clip_right (h.roomR i),clip_right (h.roomR j)]
  constructor
  · rintro ⟨⟨⟨a,l,u⟩,b,c⟩,⟨d,e,f⟩,g,k,t⟩
    exact ⟨⟨a,f,k⟩,⟨⟨l,t⟩,g,c⟩,⟨u,e⟩,d,b⟩
  · rintro ⟨⟨a,f,k⟩,⟨⟨l,t⟩,g,c⟩,⟨u,e⟩,d,b⟩
    exact ⟨⟨⟨a,l,u⟩,b,c⟩,⟨d,e,f⟩,g,k,t⟩

theorem path_iff (h : Regular B) (hp : Inside p) (i j : ι) (a : ℝ) :
    -ceiling B p j ≤ ceiling B p i + a ↔
    safe B i j (Real.exp (-a)) ∧ left B i j (Real.exp (-a)) ≤ p ∧
    p ≤ right B i j (Real.exp (-a)) := by
  have hi := cap_pos h hp i
  have hj := cap_pos h hp j
  rw [← nine_iff h hp i j (Real.exp_pos _), ← Real.log_le_log_iff (Real.exp_pos _)
    (mul_pos hi hj), Real.log_exp,Real.log_mul hi.ne' hj.ne',ceiling,ceiling]
  constructor <;> intro <;> linarith

end Panel
