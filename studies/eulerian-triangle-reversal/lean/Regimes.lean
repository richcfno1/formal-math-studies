import Increasing
namespace EulerGamma
noncomputable section

theorem quadratic (n : ℕ) : (n:ℝ)*(n-1) ≤ 2*((2:ℝ)^n-1-n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h : 0 ≤ (n:ℝ)*(n-1) := by
      cases n with
      | zero => simp
      | succ n => push_cast; simp; positivity
    linarith

theorem eventuallyNegative {r : ℝ} (hr : r < -1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, result r n 1 < 0 := by
  let a := -(1+r)
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2/a+1)
  refine ⟨k+2, by omega, fun n hn => ?_⟩
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have h : 2 < ((n:ℝ)-1)*a := (div_lt_iff₀ ha).mp (by linarith)
  have h₁ := mul_lt_mul_of_pos_left h (show (0:ℝ) < n by exact_mod_cast (show 0<n by omega))
  have h₂ := mul_le_mul_of_nonneg_right (quadratic n) ha.le
  rw [second r n (by omega)]
  unfold a at h₁ h₂
  linarith

theorem positive_iff (r : ℝ) : Positive r ↔ -1 ≤ r := by
  refine ⟨fun h => ?_,rowPositive⟩
  by_contra! hr
  obtain ⟨N,hN,e⟩ := eventuallyNegative hr
  exact (h N 1 (by omega)).not_ge (e N le_rfl).le

theorem rising_iff (r : ℝ) : Rising r ↔ -1 ≤ r := by
  refine ⟨fun h => ?_,rise⟩
  by_contra! hr
  obtain ⟨N,hN,e⟩ := eventuallyNegative hr
  have h' := h N 0 (by omega)
  rw [(edges r N).1] at h'
  linarith [e N le_rfl]

theorem allNatural (r : ℝ) :
    (∀ n i, i ≤ n → ∃ z : ℕ, result r n i = z) ↔ (∃ a : ℕ, r+1 = a) := by
  refine ⟨fun h => ?_,fun h => naturalEntry h⟩
  have hr : -1 ≤ r := by
    by_contra! hr
    obtain ⟨N,hN,e⟩ := eventuallyNegative hr
    obtain ⟨z,hz⟩ := h N 1 (by omega)
    have hneg := e N le_rfl
    rw [hz] at hneg
    exact (Nat.cast_nonneg z).not_gt hneg
  obtain ⟨z,hz⟩ := h 2 1 (by decide)
  rw [second _ _ (by decide)] at hz
  norm_num at hz
  have hz' : (2:ℝ) ≤ z := by linarith
  have hz2 : 2 ≤ z := by exact_mod_cast hz'
  refine ⟨z-2,?_⟩
  rw [Nat.cast_sub hz2]
  push_cast
  linarith

end
end EulerGamma
