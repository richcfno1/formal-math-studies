import TwoMoments

/-! Clear denominators in the extension criterion and isolate one discriminant. -/

noncomputable section
namespace Ancillary

def disc (m u v d : ℝ) : ℝ := 4*m*u*v - (d-m*u-v)^2

theorem discriminant_iff {n : ℕ} (hn : 0 < n) {u v d : ℝ}
    (hv : 0 < v) (hd : 0 < d) (hb : 0 < d-n*u-v) :
    Feasible n (u/d) (v/d) ↔ 0 ≤ disc n u v d := by
  have m : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := d-n*u-v
  have p : 0 < b := hb
  have w (z : ℝ) (a : 0 < z) :
      z/(n+z) ≤ z*(u/d)+v/d ↔ 0 ≤ u*z^2 - b*z + n*v := by
    unfold b
    field_simp
    constructor <;> intro e <;> linarith
  constructor
  · intro h
    let z := 2*n*v/b
    have a : 0 < z := by unfold z; positivity
    have e := (w z a).mp (h.2.2 z a)
    have f := mul_nonneg (sq_nonneg b) e
    have t : b^2 * (u*z^2 - b*z + n*v) = n*v * disc n u v d := by
      change _ = n*v*(4*n*u*v-b^2)
      unfold z
      field_simp
      ring
    rw [t] at f
    exact nonneg_of_mul_nonneg_right f (mul_pos m hv)
  · intro h
    have q : 0 < u := by
      by_contra! a
      have r := mul_nonpos_of_nonpos_of_nonneg a (show 0 ≤ 4*n*v by positivity)
      unfold disc at h
      nlinarith [sq_pos_of_pos hb]
    refine ⟨(div_pos q hd).le, (div_pos hv hd).le, fun z a => (w z a).mpr ?_⟩
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*u by positivity)
    change 0 ≤ 4*n*u*v - b^2 at h
    linarith [sq_nonneg (2*u*z-b)]

def denom (t : ℝ) : ℝ := ((t+2)*(t+3)*(t+4))^2

def first (x t : ℝ) : ℝ :=
  (x-2)*(x-3)/2 * ((t+3)*(t+4))^2 -
  (x-1)*(x-3)*2 * ((t+2)*(t+4))^2 +
  (x-1)*(x-2)/2*3 * ((t+2)*(t+3))^2

def second (x t : ℝ) : ℝ :=
  (t+1)^2 * ((x-2)*(x-3)/2 * ((t+3)*(t+4))^2 -
  (x-1)*(x-3) * ((t+2)*(t+4))^2 +
  (x-1)*(x-2)/2 * ((t+2)*(t+3))^2)

theorem denom_pos {t : ℝ} (ht : 0 ≤ t) : 0 < denom t := by
  unfold denom
  positivity

theorem scaled_first (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mix (lag x) (fun i => centre (nodes i) (t+1)) = first x t / denom t := by
  rw [three]
  norm_num [centre,nodes,lag,first,denom]
  field_simp
  ring

theorem scaled_second (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mix (lag x) (fun i => edge (nodes i) (t+1)) = second x t / denom t := by
  rw [three]
  norm_num [edge,nodes,lag,second,denom]
  field_simp
  ring

def passes (n : ℕ) (t : ℝ) : Prop := Feasible n (first n t / denom t) (second n t / denom t)

theorem passes_iff {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (v : 0 < second n t) (b : 0 < denom t - n*first n t - second n t) :
    passes n t ↔ 0 ≤ disc n (first n t) (second n t) (denom t) :=
  discriminant_iff hn v (denom_pos ht) b

end Ancillary
