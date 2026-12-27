import Envelopes
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Binary entropy of affine posterior reports. The logarithm is natural.
No derivative at a zero-probability outcome is used. -/
open Set Filter Topology
noncomputable section
namespace Moment
variable {l u : ℝ}

def lin (m r x : ℝ) := m+r*x

def part (m r : ℝ) (hp : ∀ x ∈ Icc l u, 0 < lin m r x) : Jet l u where
  f := fun x => Real.negMulLog (lin m r x)
  d := fun x => -r*(Real.log (lin m r x)+1)
  e := fun x => (-r^2)/(lin m r x)
  g := fun x => r^3/(lin m r x)^2
  j := fun x => -2*r^4/(lin m r x)^3
  d1 := by
    intro x hx
    have hd : HasDerivAt (lin m r) r x := by
      apply ((hasDerivAt_const x m).fun_add ((hasDerivAt_id' x).const_mul r)).congr_deriv
      simp
    have h := hp x hx
    rw [Real.negMulLog_def]
    apply (hd.neg.fun_mul (hd.log h.ne')).congr_deriv
    simp only [Pi.neg_apply]
    field_simp
    ring
  d2 := by
    intro x hx
    have hd : HasDerivAt (lin m r) r x := by
      apply ((hasDerivAt_const x m).fun_add ((hasDerivAt_id' x).const_mul r)).congr_deriv
      simp
    have h := hp x hx
    apply (((hd.log h.ne').add_const 1).const_mul (-r)).congr_deriv
    ring
  d3 := by
    intro x hx
    have hd : HasDerivAt (lin m r) r x := by
      apply ((hasDerivAt_const x m).fun_add ((hasDerivAt_id' x).const_mul r)).congr_deriv
      simp
    apply ((hasDerivAt_const x (-r^2)).fun_div hd (hp x hx).ne').congr_deriv
    ring
  d4 := by
    intro x hx
    have hd : HasDerivAt (lin m r) r x := by
      apply ((hasDerivAt_const x m).fun_add ((hasDerivAt_id' x).const_mul r)).congr_deriv
      simp
    have h := hp x hx
    apply ((hasDerivAt_const x (r^3)).fun_div (hd.fun_pow 2) (pow_ne_zero 2 h.ne')).congr_deriv
    norm_num
    field_simp

def combine (F G : Jet l u) : Jet l u where
  f := fun y => F.f y + G.f y
  d := fun y => F.d y + G.d y
  e := fun y => F.e y + G.e y
  g := fun y => F.g y + G.g y
  j := fun y => F.j y + G.j y
  d1 := fun y h => (F.d1 y h).fun_add (G.d1 y h)
  d2 := fun y h => (F.d2 y h).fun_add (G.d2 y h)
  d3 := fun y h => (F.d3 y h).fun_add (G.d3 y h)
  d4 := fun y h => (F.d4 y h).fun_add (G.d4 y h)

def entropy (m r x : ℝ) :=
  Real.negMulLog (lin m r x) + Real.negMulLog (lin (1-m) (-r) x)

def modulus (r : ℝ) := 4*r^4/3

theorem reciprocal_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p+q=1) :
    16 ≤ 1/p^3 + 1/q^3 := by
  have hb : p*q ≤ 1/4 := by nlinarith [sq_nonneg (p-q)]
  have h1 := pow_le_pow_left₀ (mul_pos hp hq).le hb 3
  have h2 : p^3+q^3=1-3*p*q := by
    linear_combination (p^2-p*q+q^2+p+q+1)*h
  rw [div_add_div _ _ (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne'),
      le_div_iff₀ (mul_pos (pow_pos hp 3) (pow_pos hq 3))]
  rw [mul_pow] at h1
  linarith

variable {W : Window} {m r : ℝ}

theorem interior_entropy (hr : r ≠ 0)
    (h : ∀ x ∈ Icc (-W.a) W.b, lin m r x ∈ Ioo 0 1) :
    Control W (entropy m r) (modulus r) := by
  have h1 (x) (hx : x ∈ Icc (-W.a) W.b) := (h x hx).1
  have h2 (x) (hx : x ∈ Icc (-W.a) W.b) : 0 < lin (1-m) (-r) x := by
    have he := (h x hx).2
    unfold lin at *
    linarith
  apply analytic_control W (combine (part m r h1) (part (1-m) (-r) h2))
    (by unfold modulus;positivity)
  intro y hy
  have hq := reciprocal_bound (h1 y hy) (h2 y hy) (by unfold lin;ring)
  simp only [combine,part,modulus]
  convert mul_le_mul_of_nonpos_left hq
    (show -2*r^4 ≤ 0 by nlinarith [sq_nonneg (r^2)]) using 1 <;> ring

theorem entropy_cont (m r : ℝ) : Continuous (entropy m r) := by
  unfold entropy lin
  exact (Real.continuous_negMulLog.comp
    (continuous_const.add (continuous_const.mul continuous_id))).add
    (Real.continuous_negMulLog.comp
      (continuous_const.add (continuous_const.mul continuous_id)))

theorem extend_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, f t ≤ g t) : f 1 ≤ g 1 := by
  have he : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    exact ⟨ht',ht⟩
  exact le_of_tendsto_of_tendsto
    (hf.continuousWithinAt (s := Iio 1) (x := 1))
    (hg.continuousWithinAt (s := Iio 1) (x := 1))
    (he.mono fun t ht => h t ht)

theorem entropy_control (hr : r ≠ 0)
    (h : ∀ x ∈ Icc (-W.a) W.b, lin m r x ∈ Icc 0 1) :
    Control W (entropy m r) (modulus r) := by
  let F := fun t => entropy ((1-t)/2+t*m) (t*r)
  let k := fun t => modulus (t*r)
  have hk : Continuous k := by unfold k modulus;fun_prop
  have he : F 1 = entropy m r := by simp [F]
  have he' : k 1 = modulus r := by simp [k]
  have hc (M : Law) : Continuous (fun t => avg M (F t)) := by
    apply continuous_finsetSum
    intro i _
    change Continuous (fun t => M.w i * F t (M.x i))
    have h1 : Continuous (fun t : ℝ => lin ((1-t)/2+t*m) (t*r) (M.x i)) := by
      unfold lin;fun_prop
    have h2 : Continuous (fun t : ℝ => lin (1-((1-t)/2+t*m)) (-(t*r)) (M.x i)) := by
      unfold lin;fun_prop
    exact continuous_const.mul ((Real.continuous_negMulLog.comp h1).add
      (Real.continuous_negMulLog.comp h2))
  have hi (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Control W (F t) (k t) := by
    apply interior_entropy (mul_ne_zero ht.1.ne' hr)
    intro x hx
    have hh := mul_nonneg ht.1.le (h x hx).1
    have hu := mul_le_of_le_one_right ht.1.le (h x hx).2
    unfold lin at *
    constructor <;> linarith [ht.2]
  refine ⟨by unfold modulus;positivity,(entropy_cont m r).continuousOn,?_,?_⟩
  · intro z M hM
    rw [← he,← he']
    exact extend_le ((hc M).add (hk.mul continuous_const))
      (hc (gauss W z)) (fun t ht => (hi t ht).up hM)
  · intro z M hM
    rw [← he,← he']
    exact extend_le ((hc (lobatto W z)).add (hk.mul continuous_const))
      (hc M) (fun t ht => (hi t ht).down hM)
end Moment
