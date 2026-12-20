import Radical

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

def z (t : ℝ) := 3 + 2 * Real.sqrt (2 + t^2)
def loss (t : ℝ) := (1-2*t)/z t

variable {x y : ℝ}

theorem zPos (t : ℝ) : 0 < z t := by unfold z; positivity

theorem zMono (hx : 0 ≤ x) (h : x ≤ y) : z x ≤ z y := by
  have j : 2 + x^2 ≤ 2 + y^2 := by nlinarith
  unfold z
  linarith [Real.sqrt_le_sqrt j]

theorem lossAnti (hx : 0 ≤ x) (h : x ≤ y) (hy : 2*y ≤ 1) : loss y ≤ loss x := by
  exact div_le_div₀ (by linarith) (by linarith) (zPos x) (zMono hx h)

theorem normalized (hx : 0 < x) (hy : 0 < y) :
    (rad x y + rad y x)^2 = (x^2+y^2) * z (x*y/(x^2+y^2)) := by
  have p := radPos hx y
  have q := radPos hy x
  have u : 0 < x^2+y^2 := by positivity
  have j : rad x y * rad y x = (x^2+y^2) * Real.sqrt (2+(x*y/(x^2+y^2))^2) := by
    have sq : (rad x y * rad y x)^2 =
        ((x^2+y^2) * Real.sqrt (2+(x*y/(x^2+y^2))^2))^2 := by
      rw [mul_pow,mul_pow,radSq,radSq,Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have a : 0 < rad x y * rad y x := by positivity
    have b : 0 ≤ (x^2+y^2) * Real.sqrt (2+(x*y/(x^2+y^2))^2) := by positivity
    nlinarith only [sq,a,b]
  unfold z
  linarith only [j,radSq x y,radSq y x]

theorem lossEq (hx : 0 < x) (hy : 0 < y) :
    loss (x*y/(x^2+y^2)) * (rad x y + rad y x)^2 = (x-y)^2 := by
  rw [normalized hx hy,loss]
  have p := zPos (x*y/(x^2+y^2))
  have q : 0 < x^2+y^2 := by positivity
  field_simp
  ring

theorem factor (hx : 0 < x) (hy : 0 < y) :
    2*raw x y = x*y*(rad x y+rad y x) *
      ((x+y-2) - (x+y)*loss (x*y/(x^2+y^2))) := by
  have p := radPos hx y
  have q := radPos hy x
  have u : 0 < rad x y + rad y x := by positivity
  apply mul_right_cancel₀ u.ne'
  unfold raw
  have j := congrArg (fun t => x*y*(x-y)*t) (radSq x y)
  have k := congrArg (fun t => x*y*(x-y)*t) (radSq y x)
  have l := congrArg (fun t => x*y*(x+y)*t) (lossEq hx hy)
  linarith only [j,k,l]

end
end Triple
