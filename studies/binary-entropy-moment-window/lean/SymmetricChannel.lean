import Symmetry

/-! One pair of extremizers works for every nonconstant binary symmetric channel. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {m r : ℝ}

theorem symmetric_jet (hr : r ≠ 0) (hs : 2*m+r*(W.b-W.a)=1)
    (h : ∀ x ∈ Icc (-W.a) W.b, lin m r x ∈ Ioo 0 1) :
    Apex W (entropy m r) (W.b-W.a) ∧ FloorAt W (entropy m r) (clipped W) := by
  have h1 (x) (hx : x ∈ Icc (-W.a) W.b) := (h x hx).1
  have h2 (x) (hx : x ∈ Icc (-W.a) W.b) : 0 < lin (1-m) (-r) x := by
    have he := (h x hx).2
    unfold lin at *
    linarith
  let F := combine (part m r h1) (part (1-m) (-r) h2)
  have hs' : EvenOn W F.f := by
    intro x
    change entropy m r (twin W x) = entropy m r x
    unfold entropy
    rw [show lin m r (twin W x) = lin (1-m) (-r) x by unfold lin twin;linarith,
      show lin (1-m) (-r) (twin W x) = lin m r x by unfold lin twin;linarith,add_comm]
  have hk : 0 < modulus r := by unfold modulus;positivity
  have hn : ∀ y ∈ Icc (-W.a) W.b, F.j y ≤ -24*modulus r := by
    intro y hy
    have hq := reciprocal_bound (h1 y hy) (h2 y hy) (by unfold lin;ring)
    simp only [F,combine,part,modulus]
    convert mul_le_mul_of_nonpos_left hq
      (show -2*r^4 ≤ 0 by nlinarith [sq_nonneg (r^2)]) using 1 <;> ring
  exact ⟨smooth_high hs' hk hn,smooth_low hs' hk hn⟩

theorem optimal_symmetric (hr : r ≠ 0) (hs : 2*m+r*(W.b-W.a)=1)
    (h : ∀ x ∈ Icc (-W.a) W.b, lin m r x ∈ Icc 0 1) :
    Apex W (entropy m r) (W.b-W.a) ∧ FloorAt W (entropy m r) (clipped W) := by
  let F := fun t => entropy ((1-t)/2+t*m) (t*r)
  have he : F 1 = entropy m r := by simp [F]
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
  have hi (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      Apex W (F t) (W.b-W.a) ∧ FloorAt W (F t) (clipped W) := by
    apply symmetric_jet (mul_ne_zero ht.1.ne' hr)
    · linear_combination t*hs
    intro x hx
    have hh := mul_nonneg ht.1.le (h x hx).1
    have hu := mul_le_of_le_one_right ht.1.le (h x hx).2
    unfold lin at *
    constructor <;> linarith [ht.2]
  rw [← he]
  refine ⟨⟨balance_in W,?_⟩,⟨clipped_in W,?_⟩⟩
  · intro y hy
    exact extend_le (hc (gauss W y)) (hc (gauss W (W.b-W.a)))
      fun t ht => (hi t ht).1.best y hy
  intro y hy
  exact extend_le (hc (lobatto W (clipped W))) (hc (lobatto W y))
    fun t ht => (hi t ht).2.best y hy

end Moment
