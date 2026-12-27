import Profiles
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact gain over a merger and the interior optimality equation. -/
noncomputable section
open Filter Topology
namespace Layer
variable {t a b : ℝ} {L R : List ℝ} {n : ℕ}

def cut (t : ℝ) (L R : List ℝ) := 2 * (L.sum + t * R.sum)

theorem split_value (t : ℝ) (L R : List ℝ) (a b : ℝ) :
    value t (L ++ a :: b :: R) = value t (L ++ (a+b) :: R) +
      a*b*(b+t*a-cut t L R) := by
  simp only [value_append,value,sq,List.sum_cons,cut]
  ring

theorem exchange (h : Best t n (L ++ a :: b :: R)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (he : x+y=a+b) :
    x*y*(y+t*x-cut t L R) ≤ a*b*(b+t*a-cut t L R) := by
  have h1 := h.legal.1
  simp only [Good,List.forall_mem_append,List.forall_mem_cons] at h1
  have hc : Feasible (L ++ x :: y :: R) := by
    refine ⟨by simp only [Good,List.forall_mem_append,List.forall_mem_cons]
               exact ⟨h1.1,hx,hy,h1.2.2.2⟩,?_⟩
    rw [← h.legal.2]
    simp only [List.sum_append,List.sum_cons]
    linarith
  have hv := h.best _ hc (by simpa using h.size)
  rw [split_value,split_value,he] at hv
  exact le_of_add_le_add_left hv

structure Pair (t a b c : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  slack : c < b+t*a
  stat : (b-a)*(b+t*a-c) = (1-t)*a*b

theorem local_pair (h : Best t n (L ++ a :: b :: R)) : Pair t a b (cut t L R) := by
  have h1 := h.legal.1
  simp only [Good,List.forall_mem_append,List.forall_mem_cons] at h1
  obtain ⟨hl,ha,hb,hr⟩ := h1
  have hc : Feasible (L ++ (a+b) :: R) := by
    refine ⟨by simp only [Good,List.forall_mem_append,List.forall_mem_cons]
               exact ⟨hl,add_pos ha hb,hr⟩,?_⟩
    simpa [add_assoc] using h.legal.2
  have hv := h.short _ hc (by simp)
  rw [split_value,lt_add_iff_pos_right] at hv
  refine ⟨ha,hb,sub_pos.mp (pos_of_mul_pos_right hv (mul_pos ha hb).le),?_⟩
  let f := fun x => x * (a+b-x) * ((a+b-x) + t*x - cut t L R)
  have hm : IsLocalMax f a := by
    show ∀ᶠ x in 𝓝 a, f x ≤ f a
    filter_upwards [Ioo_mem_nhds ha (show a < a+b by linarith)] with x hx
    unfold f
    rw [add_sub_cancel_left]
    exact exchange h hx.1 (sub_pos.mpr hx.2) (by ring)
  have dx := hasDerivAt_id' a
  have dy := dx.const_sub (a+b)
  have hz := hm.hasDerivAt_eq_zero
    ((dx.mul dy).mul ((dy.add (dx.const_mul t)).sub_const (cut t L R)))
  simp only [Pi.mul_apply] at hz
  linarith only [hz]

variable {c : ℝ}

theorem ordered (h : Pair t a b c) (ht : t ≤ 1) : a ≤ b := by
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) h.pa.le) h.pb.le
  rw [← h.stat] at h0
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h0 (sub_pos.mpr h.slack))

theorem gap_bound (h : Pair t a b c) (ht : t ≤ 1/2) (hp : 0 < t) : c < b := by
  have hab := ordered h (by linarith)
  have he : (b-a)*(b-c) = (1-2*t)*a*b + t*a^2 := by
    linear_combination h.stat
  have h1 : 0 ≤ (1-2*t)*a*b :=
    mul_nonneg (mul_nonneg (by linarith) h.pa.le) h.pb.le
  have h2 := mul_pos hp (pow_pos h.pa 2)
  exact sub_pos.mp (pos_of_mul_pos_right (he.symm ▸ add_pos_of_nonneg_of_pos h1 h2)
    (sub_nonneg.mpr hab))

theorem stationary_polynomial (h : Pair t a b c) :
    b^2 - 2*(1-t)*a*b - t*a^2 = c*(b-a) := by
  linear_combination h.stat

theorem step_bound (h : Pair t a b c) (ht : t ≤ 1) (hp : 0 ≤ t) (hc : 0 ≤ c) :
    b ≤ 3*a+c := by
  apply le_of_mul_le_mul_right _ h.pb
  have hab := ordered h ht
  have ha := h.pa
  have hr : t*a^2 ≤ t*a*b := by
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hab (mul_nonneg hp ha.le)
  nlinarith only [stationary_polynomial h,hr,mul_nonneg hc ha.le,
    mul_nonneg (mul_nonneg hp ha.le) h.pb.le,mul_nonneg ha.le h.pb.le]
end Layer
