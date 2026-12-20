import Stein
import Mathlib.Analysis.Real.Sqrt

open Finset
namespace Zigzag
noncomputable section

def q : ℝ := Real.sqrt 5 / 5
def L (x : ℝ) : ℝ := 5*(x+q)*(3*x^2+1)/16
def slope (x v : ℝ) : ℝ := 5*(3*(x+v)^2+1+3*(x+q)*(2*x+v))/16

def G (x y z : ℝ) : ℝ :=
  -(4*x^3 + (1+x)*(1-x)^2/2) +
  ((4-2*z^2)*x^2 - (1-z^2/4)*(1-x)^2 + z^2*(1+x)^2)*y +
  (4*x*z^2 + 8*z^2*(1+x))*y^2 + (12*z^2-3*z^4)*y^3

theorem q_sq : q^2 = 1/5 := by
  rw [q,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem q_pos : 0 < q := by unfold q; positivity

theorem L_min {x : ℝ} (hx : 0 ≤ x) : 5*q/16 ≤ L x := by
  unfold L
  have := q_pos
  nlinarith [mul_nonneg (by positivity : 0 ≤ 5*(x+q)) (sq_nonneg x)]

theorem L_pos {x : ℝ} (hx : 0 ≤ x) : 0 < L x :=
  lt_of_lt_of_le (by have := q_pos; positivity) (L_min hx)

theorem L_diff (x v : ℝ) : L (x+v) = L x + v * slope x v := by
  unfold L slope
  ring

theorem L_at : L q = q := by
  rw [L,q_sq]
  ring

theorem slope_at : slope q 0 = 5/4 := by
  unfold slope
  nlinarith [q_sq]

theorem kernel (x y z : ℝ) :
    dn x y z - up x y z = (x-q)*L x + y*G x y z := by
  unfold dn up L G
  ring_nf
  rw [q_sq]
  ring

end
end Zigzag
