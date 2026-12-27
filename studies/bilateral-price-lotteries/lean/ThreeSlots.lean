import Minimum
import Mathlib.Tactic.IntervalCases

/-! A finite phenomenon not visible in the asymptotics.
With three slots there are exactly two optimal lotteries. They are
reflections of one another and neither one is symmetric. -/

namespace Trade.Small
noncomputable section

def poly (r : ℝ) := 1-7*r+16*r^2-14*r^3+5*r^4
def heavy (r : ℝ) := r/(1-r)
def light (r : ℝ) := r/(1-2*r)-heavy r
def Root (r : ℝ) := r ∈ Set.Icc (3/10 : ℝ) (31/100) ∧ poly r = 0

theorem root_exists : ∃ r, Root r := by
  have h : (0:ℝ) ∈ Set.Icc (poly (31/100)) (poly (3/10)) := by
    norm_num [Set.mem_Icc,poly]
  exact intermediate_value_Icc' (by norm_num : (3:ℝ)/10 ≤ 31/100)
    (f := poly) (by unfold poly; fun_prop) h

variable {r x z : ℝ} {p q : ℕ → ℝ}

structure Constants (r a b : ℝ) : Prop where
  pos : 0 < r
  small : r < 1/3
  light_pos : 0 < b
  asym : b < a
  half : a < 1/2
  first : (1-r)*a = r
  middle : (1-a)*(1-b) = r*(2-a-b)
  split : (1-2*r)*(a+b) = r

theorem Root.constants (h : Root r) : Constants r (heavy r) (light r) := by
  obtain ⟨⟨lo,hi⟩,he⟩ := h
  have h1 : 0 < 1-r := by linarith
  have h2 : 0 < 1-2*r := by linarith
  have h3 : 0 < 1-r*2 := by linarith
  unfold poly at he
  unfold light heavy
  constructor
  · linarith
  · linarith
  · field_simp
    nlinarith
  · field_simp
    nlinarith
  · field_simp
    linarith
  · field_simp
  · field_simp
    linarith only [he]
  field_simp
  ring

def Ends (r x z : ℝ) : Prop :=
  (x = heavy r ∧ z = light r) ∨ (x = light r ∧ z = heavy r)

theorem necessary (hr : Root r) (hp : Grid 4 p) (hq : Grid 3 q) (hc : Cap 3 p q r) :
    Ends r (q 1) (1-q 2) := by
  have H := hr.constants
  let a := heavy r
  let b := light r
  let x := q 1
  let z := 1-q 2
  have c := hc.cuts hp hq
  have h1 := c 0 1 (by decide) (by decide)
  have h2 := c 3 4 (by decide) (by decide)
  have h3 := c 1 4 (by decide) (by decide)
  have h4 := c 0 3 (by decide) (by decide)
  have h5 := c 1 3 (by decide) (by decide)
  norm_num [miss,hp.zero,hp.one,hq.zero,hq.one] at h1 h2 h3 h4 h5
  have h6 := ((design_iff hq).mp ⟨p,hp,hc⟩).2.1 1 (by decide)
  norm_num at h6
  have hx0 : 0 ≤ q 1 := hq.nonneg (by decide)
  have hz0 : 0 ≤ 1-q 2 := sub_nonneg.mpr (hq.le_one (by decide))
  have ha : (1-r)*a = r := H.first
  have hb : (1-2*r)*(a+b) = r := H.split
  have hh : (1-a)*(1-b) = r*(2-a-b) := H.middle
  have hs := H.small
  have hx : x ≤ a := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-r)
    unfold x
    nlinarith
  have hz : z ≤ a := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-r)
    unfold z
    nlinarith
  have hsum : x+z ≤ a+b := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-2*r)
    unfold x z
    linarith only [hb,h5,mul_le_mul_of_nonneg_right h1 (add_nonneg hx0 hz0),
      mul_le_mul_of_nonneg_right h2 (add_nonneg hx0 hz0)]
  have hu : (1-x)*(1-z) ≤ r*(2-x-z) := by unfold x z; linarith only [h6]
  have hpos : 0 < 1-a-r := by have : a < 1/2 := H.half;linarith
  have hp1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)
  have hp2 := mul_nonneg hpos.le (sub_nonneg.mpr hsum)
  have he : (a-x)*(a-z) + (1-a-r)*(a+b-(x+z)) = 0 := by linarith only [hp1,hp2,hu,hh]
  obtain ⟨hA,hB⟩ := (add_eq_zero_iff_of_nonneg hp1 hp2).mp he
  have hD := (mul_eq_zero.mp hB).resolve_left hpos.ne'
  change (x = a ∧ z = b) ∨ (x = b ∧ z = a)
  rcases mul_eq_zero.mp hA with hx|hz
  · left; constructor <;> linarith
  right; constructor <;> linarith

def pattern (r : ℝ) (p q : ℕ → ℝ) : Prop :=
  Ends r (q 1) (1-q 2) ∧ p 1 = r ∧ p 3 = 1-r ∧ p 2 = r / (1-q 1)

theorem Ends.props (hr : Root r) (h : Ends r x z) :
    0 < x ∧ x < 1/2 ∧ 0 < z ∧ z < 1/2 ∧ (1-r)*x ≤ r ∧ (1-r)*z ≤ r ∧
    (1-x)*(1-z) = r*(2-x-z) ∧ (1-2*r)*(x+z) = r := by
  obtain ⟨hr0,hs,hb,hba,ha,h1,h2,h3⟩ := hr.constants
  have h4 := mul_le_mul_of_nonneg_left hba.le (show 0 ≤ 1-r by linarith)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem classification (hr : Root r) (hp : Grid 4 p) (hq : Grid 3 q) :
    Cap 3 p q r ↔ pattern r p q := by
  rw [cap_iff hp hq]
  have h0 := hr.constants.pos
  have hs := hr.constants.small
  constructor
  · intro c
    have he := necessary hr hp hq (c.cap hp hq)
    obtain ⟨hx,hx1,hz,hz1,_,_,hmid,hend⟩ := Ends.props hr he
    have h1 := c 0 1 (by decide) (by decide)
    have h2 := c 3 4 (by decide) (by decide)
    have h3 := c 1 3 (by decide) (by decide)
    have h4 := c 0 2 (by decide) (by decide)
    have h5 := c 2 4 (by decide) (by decide)
    norm_num [miss,hp.zero,hp.one,hq.zero,hq.one] at h1 h2 h3 h4 h5
    have he' : p 3-p 1 ≤ 1-2*r := by
      apply le_of_mul_le_mul_right _ (add_pos hx hz)
      linarith only [h3,hend]
    have hy : r ≤ p 2*(1-q 1) := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < q 2)
      linarith only [hmid,mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1-q 1 by linarith)]
    exact ⟨he,by linarith,by linarith,(eq_div_iff (by linarith : 1-q 1 ≠ 0)).mpr
      (le_antisymm h4 hy)⟩
  rintro ⟨he,ha,hb,hd⟩
  obtain ⟨hx,hx1,hz,hz1,hx2,hz2,hmid,hend⟩ := Ends.props hr he
  have h4 := (eq_div_iff (by linarith : 1-q 1 ≠ 0)).mp hd
  have h5 : (1-p 2)*q 2 = r := by
    apply mul_right_cancel₀ (show 1-q 1 ≠ 0 by linarith)
    linarith only [hmid,congrArg (· * q 2) h4]
  have h6 : p 2 ≤ 2*r := by nlinarith [hp.nonneg (by decide : 2 ≤ 4)]
  have h7 : 1-p 2 ≤ 2*r := by nlinarith [hp.le_one (by decide : 2 ≤ 4)]
  intro i j hij hj
  change j ≤ 4 at hj
  interval_cases j <;> interval_cases i <;>
    norm_num [miss,hp.zero,hp.one,hq.zero,hq.one,ha,hb] <;> linarith

def three (a b c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => 1

theorem realize (hr : Root r) (he : Ends r x z) :
    ∃ p q, Grid 4 p ∧ Grid 3 q ∧ q 1 = x ∧ 1-q 2 = z ∧ Cap 3 p q r := by
  obtain ⟨hx,hx1,hz,hz1,_,_,hmid,_⟩ := Ends.props hr he
  have h0 := hr.constants.pos
  have h1 := hr.constants.small
  let u := r/(1-x)
  have hh : u*(1-x) = r := div_mul_cancel₀ _ (by linarith)
  have ht : r ≤ u := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-x)
    nlinarith
  have hu : (1-u)*(1-z) = r := by
    apply mul_right_cancel₀ (show 1-x ≠ 0 by linarith)
    linarith only [hmid,congrArg (· * (1-z)) hh]
  have hl : u ≤ 1-r := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-z)
    nlinarith
  have hp : Grid 4 (three r u (1-r)) := by
    refine ⟨rfl,rfl,?_⟩
    intro i j hij hj
    interval_cases j <;> interval_cases i <;> norm_num [three] <;> linarith
  have hq : Grid 3 (three x (1-z) 1) := by
    refine ⟨rfl,rfl,?_⟩
    intro i j hij hj
    interval_cases j <;> interval_cases i <;> norm_num [three] <;> linarith
  refine ⟨_,_,hp,hq,rfl,sub_sub_cancel _ _,(classification hr hp hq).mpr ?_⟩
  exact ⟨by simpa only [three,sub_sub_cancel] using he,rfl,rfl,rfl⟩

theorem quartic (hr : Root r) : best 3 = r := by
  obtain ⟨p,q,hp,hq,_,_,hc⟩ := realize hr (Or.inl ⟨rfl,rfl⟩)
  have hmin := minimum (by decide : 0 < 3)
  have hle := hmin.2 (show r ∈ budgets 3 from ⟨q,hq,p,hp,hc⟩)
  obtain ⟨Q,hQ,P,hP,hC⟩ := hmin.1
  have hR : Cap 3 P Q r := fun c v a b d => (hC c v a b d).trans hle
  have he := ((classification hr hP hQ).mp hR).2.1
  have hh := hC.cuts hP hQ 0 1 (by decide) (by decide)
  norm_num [miss,hP.zero,hQ.zero,he] at hh
  exact le_antisymm hle hh

theorem optimum_root : Root (best 3) := by
  obtain ⟨r,hr⟩ := root_exists
  rw [quartic hr]
  exact hr

theorem asymmetric (hp : Grid 4 p) (hq : Grid 3 q) (hc : Cap 3 p q (best 3)) :
    q 1 ≠ 1-q 2 := by
  have ha := optimum_root.constants.asym
  rcases necessary optimum_root hp hq hc with ⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith

end
end Trade.Small
