import Exponential

open PowerSeries Finset
namespace EulerGamma
noncomputable section

def next (g : Series) (n : ℕ) (f : Fin (n+1) → ℝ) :=
  (∑ k, f k * coeff (n-k.val) g) / ((n:ℝ)+1)

def scalar (g : Series) : ℕ → ℝ
  | 0 => 1
  | n+1 => next g n (fun k => scalar g k.val)
termination_by n => n
decreasing_by exact k.isLt

def sol (g : Series) : Series := PowerSeries.mk (scalar g)

theorem convolution (f g : Series) (n : ℕ) :
    coeff n (f*g) = ∑ k : Fin (n+1), coeff k.val f * coeff (n-k.val) g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
     (fun i j => coeff i f * coeff j g),← Fin.sum_univ_eq_sum_range
       (fun k => coeff k f * coeff (n-k) g)]

@[simp] theorem sol_one (g : Series) : constantCoeff (sol g) = 1 := by
  rw [sol,constantCoeff_mk,scalar]

theorem solves (g : Series) : derivative (sol g) = sol g * g := by
  ext n
  rw [coeff_derivative,convolution]
  simp only [sol,coeff_mk]
  rw [scalar,next]
  rw [div_mul_cancel₀ _ (by positivity)]

theorem unique {f g : Series} (h : constantCoeff f = 1) (e : derivative f = f * g) :
    f = sol g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff,h,sol_one]
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
      rw [← coeff_derivative,← coeff_derivative,e,solves,convolution,convolution]
      exact sum_congr rfl fun k _ => by rw [ih k.val k.isLt]

def invPow (D : Series) (a : ℝ) := sol (C (-a) * (derivative D * D⁻¹))

@[simp] theorem invPow_one (D : Series) (a : ℝ) : constantCoeff (invPow D a) = 1 :=
  sol_one _

theorem diffPower (D : Series) (a : ℝ) :
    derivative (invPow D a) = invPow D a * (C (-a) * (derivative D * D⁻¹)) := solves _

theorem natPower {D : Series} (h : constantCoeff D = 1) (m : ℕ) :
    invPow D m * D^m = 1 := by
  have hm := PowerSeries.inv_mul_cancel D (by simp [h])
  have e : derivative (invPow D m * D^m) = 0 := by
    rw [prod,diffPower,derivative_pow]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one,pow_succ,map_neg,map_natCast]
      linear_combination -(↑(m+1):Series) * invPow D (↑(m+1)) * D^m * derivative D * hm
  have hu : invPow D m * D^m = sol 0 := unique (by simp [h]) (by rw [e,mul_zero])
  exact hu.trans (unique (f:=1) (by simp) (by simp)).symm

end
end EulerGamma
