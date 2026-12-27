import Optimum

/-! Strict support for the dual as a function of a single occupation mass. -/
open Set Real
noncomputable section
namespace RingFlow
variable {k x y : ℝ}

theorem dual_log (hk : 0 < k) (hx : 0 < x) :
    dual k x = x*span k x + 2*k*(2*log (x+root k x) - log k) := by
  have hp := root_pos hk hx
  have hq := add_pos hx hp
  have he := log_mul hp.ne' hq.ne'
  rw [root_mul hk] at he
  unfold dual force
  rw [log_div hq.ne' hp.ne',he]
  ring

theorem dual_deriv (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (dual k) (2*span k x) x := by
  let s := span k x
  have hs : 0 < s := sqrt_pos_of_pos (by positivity)
  have hd : HasDerivAt (span k) (x/s) x := by
    unfold span
    apply HasDerivAt.congr_deriv
      ((((hasDerivAt_id' x).pow 2).add_const (4*k)).sqrt (by dsimp;positivity))
    dsimp [s,span]
    ring
  have hl := (((hasDerivAt_id' x).add ((hd.sub (hasDerivAt_id' x)).div_const 2)).log
    (show x+root k x ≠ 0 from (add_pos hx (root_pos hk hx)).ne'))
  have ht := ((hasDerivAt_id' x).mul hd).add
    ((((hl.const_mul 2).sub_const (log k))).const_mul (2*k))
  have he : dual k =ᶠ[nhds x] fun y =>
      y*span k y + 2*k*(2*log (y+root k y)-log k) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy => dual_log hk hy
  apply (ht.congr_of_eventuallyEq he).congr_deriv
  have hsq : s^2 = x^2+4*k := sq_sqrt (by positivity)
  change 1*s+x*(x/s)+2*k*(2*((1+(x/s-1)/2)/(x+(s-x)/2))) = 2*s
  have hx' : 0 < x+(s-x)/2 := by linarith
  have eq : (1+(x/s-1)/2)/(x+(s-x)/2) = 1/s := by
    rw [div_eq_div_iff hx'.ne' hs.ne']
    field_simp
    ring
  rw [eq]
  field_simp
  linarith only [hsq]

theorem dual_secant (hk : 0 < k) (hx : 0 < x) (h : x < y) :
    2*span k x * (y-x) < dual k y-dual k x ∧
      dual k y-dual k x < 2*span k y * (y-x) := by
  have hd (z : ℝ) (hz : z ∈ Icc x y) := dual_deriv hk (hx.trans_le hz.1)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (dual k) (fun t => 2*span k t)
    h (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h1 : span k x < span k z := sqrt_lt_sqrt (by positivity) (by nlinarith [hz.1])
  have h2 : span k z < span k y := sqrt_lt_sqrt (by positivity) (by nlinarith [hz.2,hz.1])
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  constructor <;> exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr h)

theorem supporting (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    dual k y + 2*span k y*(x-y) ≤ dual k x := by
  rcases lt_trichotomy x y with h|h|h
  · linarith only [(dual_secant hk hx h).2]
  · simp [h]
  linarith only [(dual_secant hk hy h).1]

theorem touching (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (he : dual k y + 2*span k y*(x-y) = dual k x) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · linarith only [he,(dual_secant hk hx h).2]
  · exact h
  linarith only [he,(dual_secant hk hy h).1]
end RingFlow
