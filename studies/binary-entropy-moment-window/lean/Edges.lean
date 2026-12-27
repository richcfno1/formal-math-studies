import Extremes

/-! Collapse of both slices at the ends, and the moving right endpoint. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {z : ℝ}

theorem pair_left (W : Window) :
    p W (left W) = -W.a ∧ q W (left W) = W.v/W.a := by
  have he : (-W.a-p W (left W))*(-W.a-q W (left W)) = 0 := by
    rw [product_rule]
    unfold left
    linear_combination div_mul_cancel₀ W.v W.pa.ne'
  have hn := (show -W.a < q W (left W) by linarith [W.pa,(pq_sign W (left W)).2])
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn.ne))
  have hs := pq_add W (left W)
  refine ⟨hp.symm,?_⟩
  unfold left at hs
  linarith!

theorem pair_right (W : Window) :
    p W (right W) = -(W.v/W.b) ∧ q W (right W) = W.b := by
  have he : (W.b-p W (right W))*(W.b-q W (right W)) = 0 := by
    rw [product_rule]
    unfold right
    linear_combination div_mul_cancel₀ W.v W.pb.ne'
  have hn := (show p W (right W) < W.b by linarith [W.pb,(pq_sign W (right W)).1])
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn.ne'))
  have hs := pq_add W (right W)
  refine ⟨?_,hq.symm⟩
  unfold right at hs
  linarith!

theorem close_left (W : Window) (f : ℝ → ℝ) :
    high W f (left W) = low W f (left W) := by
  apply bottom_unique (gauss_slice (left_mem_Icc.mpr (separated W).le))
  rw [gauss_value,(pair_left W).1,(pair_left W).2]
  simp [pinned,mid_left]

theorem close_right (W : Window) (f : ℝ → ℝ) :
    high W f (right W) = low W f (right W) := by
  apply bottom_unique (gauss_slice (right_mem_Icc.mpr (separated W).le))
  rw [gauss_value,(pair_right W).1,(pair_right W).2]
  simp [pinned,mid_right]

theorem strict_pair (hz : z ∈ band W) (hn : z ≠ left W) :
    W.v < W.a * q W z := by
  have ha := ((band_pairs W z).mp hz).1
  have hp : -W.a < p W z := by
    apply ha.lt_of_ne
    intro he
    apply hn
    have h1 := pq_mul W z
    have h2 := pq_add W z
    have h3 : W.v/W.a = q W z :=
      (div_eq_iff W.pa.ne').mpr (by rw [← he] at h1;linarith)
    unfold left
    linarith
  linarith [mul_lt_mul_of_pos_right hp (pq_sign W z).2,pq_mul W z]

def narrow (W : Window) (r : ℝ) (hr : 0 < r) (hv : W.v < W.a*r) : Window :=
  ⟨W.a,r,W.v,W.pa,hr,W.pv,hv⟩

theorem narrow_band (hz : z ∈ band W) {r : ℝ} (hr : 0 < r)
    (hv : W.v < W.a*r) (hq : q W z ≤ r) : z ∈ band (narrow W r hr hv) :=
  (band_pairs _ _).mpr ⟨((band_pairs W z).mp hz).1,hq⟩

theorem narrow_edge (W : Window) (z : ℝ) (hv : W.v < W.a*q W z) :
    right (narrow W (q W z) (pq_sign W z).2 hv) = z := by
  change q W z - W.v / q W z = z
  have he : W.v / q W z = -p W z :=
    (div_eq_iff (pq_sign W z).2.ne').mpr (by linarith [pq_mul W z])
  linarith [pq_add W z]

theorem extend_slice {r : ℝ} (hr : 0 < r) (hv : W.v < W.a*r)
    (hu : r ≤ W.b) {M : Law} (h : Slice (narrow W r hr hv) z M) :
    Slice W z M := ⟨⟨h.nn,fun i => ⟨(h.loc i).1,(h.loc i).2.trans hu⟩,
      h.mass,h.one,h.two⟩,h.three⟩
end Moment
