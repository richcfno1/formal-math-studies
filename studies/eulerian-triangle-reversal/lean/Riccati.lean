import Solution

open PowerSeries
namespace EulerGamma
noncomputable section

def A (c : ℝ) : Series := PowerSeries.mk fun n =>
  if n=0 then 0 else c^(n-1)/(n.factorial : ℝ)

@[simp] theorem A_zero (c : ℝ) : constantCoeff (A c) = 0 := by simp [A]

theorem diffA (c : ℝ) : derivative (A c) = E c := by
  ext n
  rw [coeff_derivative,coeffE,A,coeff_mk]
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.factorial_succ]
  push_cast
  have h : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem expShift (c : ℝ) : 1 + C c * A c = E c := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_add,coeff_one,coeff_C_mul,coeffE,A,coeff_mk]
    simp [pow_succ]
    ring

def D (u v : ℝ) : Series := 1 - C v * A (u-v)
def R (u v : ℝ) := A (u-v) * (D u v)⁻¹

@[simp] theorem constD (u v : ℝ) : constantCoeff (D u v) = 1 := by simp [D]

@[simp] theorem constR (u v : ℝ) : constantCoeff (R u v) = 0 := by simp [R]

theorem Dunit (u v : ℝ) : (D u v)⁻¹ * D u v = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

theorem Rmul (u v : ℝ) : R u v * D u v = A (u-v) := by
  rw [R,mul_assoc,Dunit,mul_one]

theorem rawD (u v : ℝ) : C (u-v) * D u v = C u - C v * E (u-v) := by
  rw [D,← expShift,map_sub]
  ring

theorem expD (u v : ℝ) : (1+C u * R u v) * D u v = E (u-v) := by
  rw [add_mul,one_mul,mul_assoc,Rmul,← expShift,map_sub,D]
  ring

theorem diffD (u v : ℝ) : derivative (D u v) = -(C v * E (u-v)) := by
  rw [D,map_sub,prod,diffA,derivative_C]
  simp

theorem logD (u v : ℝ) :
    derivative (D u v) * (D u v)⁻¹ = -(C v * (1+C u * R u v)) := by
  rw [diffD,← expD]
  have h := Dunit u v
  linear_combination -(C v * (1+C u * R u v)) * h

theorem riccati (u v : ℝ) :
    derivative (R u v) = 1+C (u+v) * R u v + C (u*v) * R u v ^ 2 := by
  have h := congrArg (fun f : Series => derivative f) (Rmul u v)
  rw [prod,diffA,diffD,← expD] at h
  have hn : D u v ≠ 0 := by
    intro e
    have hc := constD u v
    simp [e] at hc
  apply mul_right_cancel₀ hn
  rw [map_add,map_mul]
  linear_combination h

end
end EulerGamma
