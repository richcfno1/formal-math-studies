import BernoulliRow

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

theorem D_one : D 1=1 := by
  simp [apply_D,taylor_apply]

theorem in_range (n : ℕ) : X^n ∈ LinearMap.range D := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1,by rw [D_one,pow_zero]⟩
    | succ m =>
      have u : (∑ j ∈ range (m+1),b m j • X^j) ∈ LinearMap.range D := by
        apply Submodule.sum_mem
        intro j hj
        exact Submodule.smul_mem _ _ (ih _ (mem_range.mp hj))
      have v : D (P m) ∈ LinearMap.range D := ⟨_,rfl⟩
      have t := Submodule.smul_mem _ ((m:ℚ)+1) (Submodule.sub_mem _ v u)
      have w : (m:ℚ)+1 ≠ 0 := by positivity
      rw [row,add_sub_cancel_left,smul_inv_smul₀ w] at t
      exact t

theorem surjective : Function.Surjective D := by
  intro p
  apply LinearMap.mem_range.mp
  rw [p.as_sum_range_C_mul_X_pow]
  apply Submodule.sum_mem
  intro i _
  rw [←smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (in_range i)

def inverse := (LinearEquiv.ofBijective D ⟨injective,surjective⟩).symm

theorem right_inv (f : ℚ[X]) : D (inverse f)=f :=
  (LinearEquiv.ofBijective D ⟨injective,surjective⟩).apply_symm_apply _

theorem left_inv (f : ℚ[X]) : inverse (D f)=f := injective (right_inv _)

def V (m : ℕ) := inverse (X^m)
def U (m : ℕ) := taylor 1 (V m)
def K (m : ℕ) := -(V m).eval 0

theorem v_zero : V 0 = 1 := by
  apply injective
  rw [V,right_inv,D_one,pow_zero]

theorem u_zero : U 0 = 1 := by simp [U,v_zero,taylor_apply]

theorem lin (m : ℕ) :
    P m=(∑ j ∈ range (m+1),b m j • V j)+((m:ℚ)+1)⁻¹ • V (m+1) := by
  have h := congrArg inverse (row m)
  rw [left_inv,map_add,map_sum,map_smul] at h
  simp only [map_smul] at h
  exact h

theorem v_rec (m : ℕ) :
    V (m+1)=((m:ℚ)+1) • (P m-∑ j ∈ range (m+1),b m j • V j) := by
  have w : (m:ℚ)+1 ≠ 0 := by positivity
  rw [lin,add_sub_cancel_left,smul_inv_smul₀ w]

theorem u_rec (m : ℕ) :
    U (m+1)=((m:ℚ)+1) • (taylor 1 (P m)-∑ j ∈ range (m+1),b m j • U j) := by
  simp only [U,v_rec,map_smul,map_sub,map_sum]

theorem deriv (p : ℚ[X]) : D (derivative p)=derivative (D p) := by
  simp [apply_D,taylor_derivative]

theorem v_deriv (m : ℕ) : derivative (V (m+1))=((m:ℚ)+1) • V m := by
  apply injective
  rw [deriv,map_smul,V,V,right_inv,right_inv,derivative_X_pow_succ,smul_eq_C_mul]

theorem u_deriv (m : ℕ) : derivative (U (m+1))=((m:ℚ)+1) • U m := by
  rw [U,U,←taylor_derivative,v_deriv,map_smul]

end
end Ledin
