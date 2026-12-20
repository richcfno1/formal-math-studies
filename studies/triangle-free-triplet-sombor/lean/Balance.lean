import Normalize

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {x y u v : ℝ}

theorem amplitude {p q r s : ℝ} (hp : 0 < p) (h : p < q) (g : 2*q ≤ s)
    (j : r+2*p = s+2*q) : p^2*r < q^2*s := by
  have a : 0 < (p+q)*s - 2*p^2 := by
    have b := mul_le_mul_of_nonneg_left g (show 0 ≤ p+q by linarith)
    nlinarith
  have b := mul_pos (sub_pos.mpr h) a
  have c := congrArg (fun t => p^2*t) j
  linarith only [b,c]

theorem stronger (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : x+y=u+v) (j : x*y < u*v) :
    x*y*(rad x y+rad y x) < u*v*(rad u v+rad v u) := by
  have g : x*y/(x^2+y^2) ≤ u*v/(u^2+v^2) :=
    div_le_div₀ (by positivity) j.le (by positivity)
      (by nlinarith [congrArg (fun t : ℝ => t^2) h])
  have w := amplitude (by positivity) j (show 2*(u*v) ≤ u^2+v^2 by nlinarith [sq_nonneg (u-v)])
    (r:=x^2+y^2) (by nlinarith [congrArg (fun t : ℝ => t^2) h])
  have p := zMono (by positivity) g
  have q := zPos (x*y/(x^2+y^2))
  have l : (x*y*(rad x y+rad y x))^2 < (u*v*(rad u v+rad v u))^2 := by
    rw [mul_pow (x*y),mul_pow (u*v),normalized hx hy,normalized hu hv,
      ← mul_assoc ((x*y)^2),← mul_assoc ((u*v)^2)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right w q)
      (mul_le_mul_of_nonneg_left p (by positivity))
  have t : 0 ≤ u*v*(rad u v+rad v u) := by unfold rad; positivity
  nlinarith only [l,t]

theorem rawStrict (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : 1 < u) (hv : 1 < v)
    (h : x+y=u+v) (j : x*y < u*v) : raw x y < raw u v := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have g : x*y/(x^2+y^2) ≤ u*v/(u^2+v^2) :=
    div_le_div₀ (by positivity) j.le (by positivity)
      (by nlinarith [congrArg (fun t : ℝ => t^2) h])
  have a := lossAnti (by positivity) g (by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u-v)])
  have b : 0 < (u+v-2) - (u+v)*loss (u*v/(u^2+v^2)) := by
    have k : 0 < 2*raw u v := by have := rawPos hu hv; positivity
    rw [factor pu pv] at k
    exact pos_of_mul_pos_right k (by unfold rad; positivity)
  have c : (x+y-2) - (x+y)*loss (x*y/(x^2+y^2)) ≤
      (u+v-2) - (u+v)*loss (u*v/(u^2+v^2)) := by
    rw [h]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left a (by positivity)) _
  have d := mul_lt_mul_of_pos_right (stronger px py pu pv h j) b
  have e := mul_le_mul_of_nonneg_left c
    (show 0 ≤ x*y*(rad x y+rad y x) by unfold rad; positivity)
  have l := lt_of_le_of_lt e d
  rw [←factor px py,←factor pu pv] at l
  linarith

end
end Triple
