import Triples

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

def rad (x y : ℝ) := Real.sqrt (x^2 + 2*y^2)

def g (n x : ℝ) := (x-1)*rad x (n-x)

def charge (x y : ℝ) := 1/x + 1/y

def raw (x y : ℝ) := x*y*((x-1)*rad x y + (y-1)*rad y x)

def a (n : ℕ) : ℝ := ↑(n/2)
def b (n : ℕ) : ℝ := ↑(n - n/2)
def cap (n : ℕ) := raw (a n) (b n)
def price (n : ℕ) := cap n / n

variable {x y n : ℝ}

theorem radSq (x y : ℝ) : rad x y ^ 2 = x^2 + 2*y^2 :=
  Real.sq_sqrt (by positivity)

theorem radPos (hx : 0 < x) (y : ℝ) : 0 < rad x y := by unfold rad; positivity

theorem rawPos (hx : 1 < x) (hy : 1 < y) : 0 < raw x y := by
  have p := radPos (by linarith : 0 < x) y
  have q := radPos (by linarith : 0 < y) x
  unfold raw
  exact mul_pos (mul_pos (by linarith) (by linarith))
    (add_pos (mul_pos (by linarith) p) (mul_pos (by linarith) q))

theorem gMono (n : ℝ) (hx : 1 ≤ x) (h : x ≤ y) : g n x ≤ g n y := by
  have d : 2*(y^2+2*(n-y)^2) ≥ (x-1)*(4*n-3*x-3*y) := by
    have p := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)
    nlinarith [sq_nonneg (3*y-2*n),sq_nonneg (3*(x-1)-n),sq_nonneg n]
  have t : (x-1)^2 * (x^2+2*(n-x)^2) ≤ (y-1)^2 * (y^2+2*(n-y)^2) := by
    have p := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)
    have q := mul_le_mul_of_nonneg_left d p
    have r := mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y^2+2*(n-y)^2 by positivity)
    linarith
  have hy : 1 ≤ y := hx.trans h
  have right : 0 ≤ g n y := mul_nonneg (sub_nonneg.mpr hy) (Real.sqrt_nonneg _)
  have sq : (g n x)^2 ≤ (g n y)^2 := by
    rw [g,g,mul_pow,mul_pow,radSq,radSq]
    exact t
  nlinarith

theorem pieces {m : ℕ} (h : 4 ≤ m) :
    1 < a m ∧ 1 < b m ∧ a m + b m = m := by
  unfold a b
  refine ⟨?_,?_,?_⟩ <;> exact_mod_cast (by omega)

theorem pricePos {m : ℕ} (h : 4 ≤ m) : 0 < price m := by
  obtain ⟨p,q,_⟩ := pieces h
  exact div_pos (rawPos p q) (by exact_mod_cast (show 0 < m by omega))

end
end Triple
