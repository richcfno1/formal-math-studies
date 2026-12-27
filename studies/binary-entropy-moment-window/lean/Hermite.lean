import Rolle4

/-! Hermite envelopes with the fourth-derivative remainder retained. -/
open Set
noncomputable section
namespace Moment

variable {l u a b x κ : ℝ}

def cubic (P : ℝ → ℝ) :=
  ∃ A B C D : ℝ, ∀ x, P x = A + B*x + C*x^2 + D*x^3

def poly4 (l u A B C D E : ℝ) : Jet l u where
  f := fun x => A + B*x + C*x^2 + D*x^3 + E*x^4
  d := fun x => B + 2*C*x + 3*D*x^2 + 4*E*x^3
  e := fun x => 2*C + 6*D*x + 12*E*x^2
  g := fun x => 6*D + 24*E*x
  j := fun _ => 24*E
  d1 := by
    intro x _
    have h := hasDerivAt_id' x
    apply HasDerivAt.congr_deriv
      (((((hasDerivAt_const x A).fun_add (h.const_mul B)).fun_add
        ((h.fun_pow 2).const_mul C)).fun_add ((h.fun_pow 3).const_mul D)).fun_add
        ((h.fun_pow 4).const_mul E))
    norm_num
    ring
  d2 := by
    intro x _
    have h := hasDerivAt_id' x
    apply HasDerivAt.congr_deriv
      ((((hasDerivAt_const x B).fun_add (h.const_mul (2*C))).fun_add
        ((h.fun_pow 2).const_mul (3*D))).fun_add ((h.fun_pow 3).const_mul (4*E)))
    norm_num
    ring
  d3 := by
    intro x _
    have h := hasDerivAt_id' x
    apply HasDerivAt.congr_deriv
      (((hasDerivAt_const x (2*C)).fun_add (h.const_mul (6*D))).fun_add
        ((h.fun_pow 2).const_mul (12*E)))
    norm_num
    ring
  d4 := by
    intro x _
    simpa using (hasDerivAt_const x (6*D)).fun_add ((hasDerivAt_id' x).const_mul (24*E))

def pane (A B C D a b x : ℝ) := A+B*(x-a)+C*(x-a)^2+D*(x-a)^2*(x-b)

def zeros (a b c x : ℝ) := (x-a)^2*(x-b)*(x-c)

theorem pane_cubic (A B C D a b : ℝ) : cubic (pane A B C D a b) := by
  refine ⟨A-B*a+C*a^2-D*a^2*b,B-2*C*a+D*(a^2+2*a*b),C-D*(2*a+b),D,?_⟩
  intro x
  unfold pane
  ring

theorem pane_deriv (A B C D a b x : ℝ) : HasDerivAt (pane A B C D a b)
    (B+2*C*(x-a)+D*(2*(x-a)*(x-b)+(x-a)^2)) x := by
  have h := (hasDerivAt_id' x).sub_const a
  apply HasDerivAt.congr_deriv
    ((((hasDerivAt_const x A).fun_add (h.const_mul B)).fun_add
      ((h.fun_pow 2).const_mul C)).fun_add (((h.fun_pow 2).const_mul D).fun_mul
        ((hasDerivAt_id' x).sub_const b)))
  norm_num
  ring

theorem zeros_deriv (a b c : ℝ) : HasDerivAt (zeros a b c) 0 a := by
  have h := hasDerivAt_id' a
  apply HasDerivAt.congr_deriv
    ((((h.sub_const a).fun_pow 2).fun_mul (h.sub_const b)).fun_mul (h.sub_const c))
  simp

theorem remainder (F : Jet l u) (hκ : ∀ y ∈ Icc l u, F.j y ≤ -24*κ)
    {P : ℝ → ℝ} (hp : cubic P) (a b c E : ℝ) (he : -κ < E) :
    ∃ G : Jet l u, (∀ y, G.f y = F.f y - (P y + E*zeros a b c y)) ∧
      (∀ y ∈ Icc l u, G.j y < 0) := by
  obtain ⟨A,B,C,D,h⟩ := hp
  let U := poly4 l u (A+E*a^2*b*c) (B-E*(2*a*b*c+a^2*(b+c)))
    (C+E*(a^2+2*a*(b+c)+b*c)) (D-E*(2*a+b+c)) E
  refine ⟨minus F U,?_,?_⟩
  · intro y
    simp only [minus,U,poly4,h,zeros]
    ring
  · intro y hy
    simp only [minus,U,poly4]
    linarith [hκ y hy]

theorem contact_deriv (F G : Jet l u) {P : ℝ → ℝ} {a b c E y : ℝ}
    (h : ∀ x, G.f x = F.f x - (P x + E*zeros a b c x))
    (hy : y ∈ Icc l u) (hp : HasDerivAt P (F.d y) y)
    (hw : HasDerivAt (zeros a b c) 0 y) : G.d y = 0 := by
  have he := (F.d1 y hy).fun_sub (hp.fun_add (hw.const_mul E))
  rw [← funext h] at he
  simpa using (G.d1 y hy).unique he

theorem majorant (F : Jet l u) (hκ : ∀ y ∈ Icc l u, F.j y ≤ -24*κ)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a < b) :
    ∃ P, cubic P ∧ P a = F.f a ∧ P b = F.f b ∧
      ∀ x ∈ Icc l u, F.f x + κ*((x-a)*(x-b))^2 ≤ P x := by
  have hne := (sub_pos.mpr hab).ne'
  let C := (F.f b-F.f a-F.d a*(b-a))/(b-a)^2
  let D := (F.d b-F.d a-2*C*(b-a))/(b-a)^2
  let P := pane (F.f a) (F.d a) C D a b
  have cp : cubic P := pane_cubic _ _ _ _ _ _
  have pa : P a = F.f a := by simp [P,pane]
  have pb : P b = F.f b := by
    unfold P pane
    rw [sub_self,mul_zero,add_zero]
    unfold C
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hne)]
    ring
  have da : HasDerivAt P (F.d a) a := by
    simpa using pane_deriv (F.f a) (F.d a) C D a b a
  have db : HasDerivAt P (F.d b) b := by
    apply (pane_deriv _ _ _ _ _ _ _).congr_deriv
    rw [sub_self,mul_zero,zero_add]
    unfold D
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hne)]
    ring
  refine ⟨P,cp,pa,pb,?_⟩
  intro x hx
  by_cases xa : x = a
  · simp [xa,pa]
  by_cases xb : x = b
  · simp [xb,pb]
  have he : zeros a b b x = ((x-a)*(x-b))^2 := by unfold zeros;ring
  have hw : 0 < zeros a b b x := he ▸ sq_pos_of_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr xa) (sub_ne_zero.mpr xb))
  by_contra! hn
  let E := (F.f x-P x)/zeros a b b x
  have hp : -κ < E := by
    rw [show E = _ from rfl,lt_div_iff₀ hw,he]
    linarith
  obtain ⟨G,h,hg⟩ := remainder F hκ cp a b b E hp
  have hw' : HasDerivAt (zeros a b b) 0 b := by
    rw [show zeros a b b = zeros b a a by funext y; unfold zeros;ring]
    exact zeros_deriv _ _ _
  apply double_contacts G hg ha hb hab (by simp [h,pa,zeros]) (by simp [h,pb,zeros])
    (contact_deriv F G h ha da (zeros_deriv _ _ _)) (contact_deriv F G h hb db hw') hx xa xb
  rw [h]
  unfold E
  rw [div_mul_cancel₀ _ hw.ne']
  ring

theorem minorant (F : Jet l u) (hκ : ∀ y ∈ Icc l u, F.j y ≤ -24*κ)
    (ha : a ∈ Ioo l u) :
    ∃ P, cubic P ∧ P l = F.f l ∧ P a = F.f a ∧ P u = F.f u ∧
      ∀ x ∈ Icc l u, P x + κ*((x-l)*(u-x)*(x-a)^2) ≤ F.f x := by
  let R := fun y => (F.f y-F.f a-F.d a*(y-a))/(y-a)^2
  let D := (R u - R l)/(u-l)
  let P := pane (F.f a) (F.d a) (R l) D a l
  have hr (y : ℝ) (h : y ≠ a) : R y * (y-a)^2 = F.f y-F.f a-F.d a*(y-a) :=
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))
  have cp : cubic P := pane_cubic _ _ _ _ _ _
  have pa : P a = F.f a := by simp [P,pane]
  have pl : P l = F.f l := by
    unfold P pane
    rw [sub_self,mul_zero,hr l ha.1.ne]
    ring
  have pu : P u = F.f u := by
    have hd : D * (u-l) = R u-R l := div_mul_cancel₀ _ (sub_pos.mpr (ha.1.trans ha.2)).ne'
    unfold P pane
    linear_combination hr u ha.2.ne' + (u-a)^2 * hd
  have da : HasDerivAt P (F.d a) a := by simpa using pane_deriv (F.f a) (F.d a) (R l) D a l a
  refine ⟨P,cp,pl,pa,pu,?_⟩
  intro x hx
  rcases hx.1.eq_or_lt with rfl|hx1
  · simp [pl]
  rcases hx.2.eq_or_lt with rfl|hx2
  · simp [pu]
  by_cases xa : x = a
  · simp [xa,pa]
  have hw : zeros a l u x < 0 := mul_neg_of_pos_of_neg
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr xa)) (sub_pos.mpr hx1)) (sub_neg.mpr hx2)
  by_contra! hn
  let E := (F.f x-P x)/zeros a l u x
  have hp : -κ < E := by
    unfold E
    rw [lt_div_iff_of_neg hw]
    unfold zeros
    linarith
  obtain ⟨G,h,hg⟩ := remainder F hκ cp a l u E hp
  apply edge_contacts G hg ha (by simp [h,pl,zeros]) (by simp [h,pu,zeros])
    (by simp [h,pa,zeros]) (contact_deriv F G h (Ioo_subset_Icc_self ha) da
    (zeros_deriv _ _ _)) ⟨hx1,hx2⟩ xa
  rw [h]
  unfold E
  rw [div_mul_cancel₀ _ hw.ne]
  ring
end Moment
