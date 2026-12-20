import Base

namespace Peak
noncomputable section

theorem K_cont (d : ℕ) : Continuous (fun p : ℝ × ℝ => K d p.1 p.2) := by
  unfold K
  fun_prop

theorem K_symm (d : ℕ) (x y : ℝ) : K d x y = K d y x := by
  rw [K,K,add_comm x,abs_sub_comm]

theorem K_pos {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    0 < K d x y := by
  have h : |x-y| < x+y := abs_lt.mpr ⟨by linarith,by linarith⟩
  have u := pow_lt_pow_left₀ h (abs_nonneg _) (show d-1 ≠ 0 by omega)
  exact div_pos (sub_pos.mpr u) (by positivity)

theorem K_nonneg (d : ℕ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0 ≤ K d x y := by
  have h : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _)) (by positivity)

theorem K_zero (d : ℕ) {x : ℝ} (hx : 0≤x) : K d x 0 = 0 := by
  simp [K,abs_of_nonneg hx]

end
end Peak
