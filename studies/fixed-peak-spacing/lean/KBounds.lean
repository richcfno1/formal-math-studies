import KBoundsSteps

namespace Peak
noncomputable section

theorem K_step_pair {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)*K d x y ≤ d*K (d+1) x y ∧
    d*K (d+1) x y ≤ (x+y+|x-y|)*K d x y := by
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at eq
  subst d
  have h₁ : K (m+2) x y = KB.F (m+1) x y / (2*((m+1).factorial : ℝ)) := by
    rw [K,show m+2-1=m+1 by omega]
    rfl
  have h₂ : ((m+2 : ℕ) : ℝ) * K (m+2+1) x y =
      KB.F (m+2) x y / (2*((m+1).factorial : ℝ)) := by
    rw [K,show m+2+1-1=m+2 by omega,Nat.factorial_succ (m+1),KB.F]
    push_cast
    field_simp
    ring
  rw [h₂,h₁,← mul_div_assoc,← mul_div_assoc]
  obtain ⟨l,r⟩ := KB.steps m hx hy
  exact ⟨div_le_div_of_nonneg_right l (by positivity),div_le_div_of_nonneg_right r (by positivity)⟩

theorem K_step_lo {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (x+y)*K d x y ≤ d*K (d+1) x y := (K_step_pair hd hx.1 hy.1).1

theorem K_step_hi {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    d*K (d+1) x y ≤ 2*K d x y := by
  refine (K_step_pair hd hx.1 hy.1).2.trans ?_
  apply mul_le_mul_of_nonneg_right _ (K_nonneg d hx.1 hy.1)
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hy.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hx.2]

theorem K_step_sharp {d : ℕ} (hd : 4 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    d*K (d+1) x y ≤ (1+x+(1-x)^3 / ((d:ℝ)-1)) * K d x y := by
  rcases le_total y x with h|h
  · refine (K_step_pair (d := d) (by omega) hx.1 hy.1).2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (K_nonneg d hx.1 hy.1)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have p : 0 ≤ 1-x := sub_nonneg.mpr hx.2
    have q : 0 ≤ (d:ℝ)-1 := by exact_mod_cast (show 0 ≤ (d:ℤ)-1 by omega)
    linarith [show 0 ≤ (1-x)^3 / ((d:ℝ)-1) by positivity]
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at eq
  subst d
  have h₁ : K (m+4) x y = KB.F (m+3) x y / (2*((m+3).factorial : ℝ)) := by
    rw [K,show m+4-1=m+3 by omega]
    rfl
  have h₂ : ((m+4 : ℕ) : ℝ)*K (m+4+1) x y =
      KB.F (m+4) x y / (2*((m+3).factorial : ℝ)) := by
    rw [K,show m+4+1-1=m+4 by omega,Nat.factorial_succ (m+3),KB.F]
    push_cast
    field_simp
    ring
  rw [h₂,h₁,← mul_div_assoc,show ((m+4 : ℕ) : ℝ)-1=(m:ℝ)+3 by push_cast; ring]
  exact div_le_div_of_nonneg_right (KB.sharper m hx hy h) (by positivity)

end
end Peak
