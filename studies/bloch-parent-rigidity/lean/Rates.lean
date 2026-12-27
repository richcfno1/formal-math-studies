import Noise

/-! A uniform fourth-power bound, including contacts with zero dual weight. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

variable {s : ℝ} {w : I → ℝ} {c : Chart E}

theorem mass_le_one (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) (i : I) :
    r i ≤ 1 :=
  (Finset.single_le_sum (f := r) (fun j _ => (hr j).le) (Finset.mem_univ i)).trans_eq one

theorem cost_le_one (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) (hw : Prob w) :
    cost r w ≤ 1 := by
  refine le_trans ?_ hw.2.le
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw.1 i)
    (pow_le_one₀ (hr i).le (mass_le_one hr one i))

theorem total_loss (hr : ∀ i, 0 < r i) (t : Tight r v x)
    (g : Good r (dimmed s v) c) (hs : s ≤ 1) :
    (∑ i, r i * loss r v x s c i) ≤ (1-s) + ‖s • x - c.x‖ := by
  have e (i : I) : loss r v x s c i ≤ (1-s) + ‖s • x - c.x‖ := by
    rw [loss_formula hr t, norm_sub_rev]
    exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hs) (mass_le_one hr g.1 i))
      (projection (ray_unit hr t i) _)
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (e i) (hr i).le)).trans_eq ?_
  rw [← Finset.sum_mul,g.1,one_mul]

theorem fourth_rate (hr : ∀ i, 0 < r i) (t : Tight r v x)
    (a : Contact r v x w) (g : Good r (dimmed s v) c) (s0 : 0 ≤ s) (hs : s ≤ 1) :
    ‖c.t • ∑ i, ray r v x i‖^4 ≤ 1536 * (1-s) := by
  have h := (center_drift a g).trans (mul_le_of_le_one_right
    (sub_nonneg.mpr (pow_le_one₀ s0 hs)) (cost_le_one hr g.1 a.1))
  have j := (imbalance hr t g).trans (mul_le_mul_of_nonneg_left
    (total_loss hr t g hs) (by norm_num))
  refine le_trans (b := (16*((1-s) + ‖s • x - c.x‖))^2) ?_ ?_
  · rw [pow_mul _ 2 2]
    exact pow_le_pow_left₀ (sq_nonneg _) j 2
  · nlinarith only [h,sq_nonneg (1-s-‖s • x-c.x‖),mul_nonneg s0 (sub_nonneg.mpr hs),
      sq_nonneg (1-s)]

theorem unique_rate (hr : ∀ i, 0 < r i) (h : ∃! P, Parent r (contrast v) P) :
    ∃ x, Tight r v x ∧ ∑ i, ray r v x i ≠ 0 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ P, Parent r (contrast (dimmed s v)) P →
      ∀ j, |P.t j|^4 * ‖∑ i, ray r v x i‖^4 ≤ 1536 * (1-s) := by
  obtain ⟨_,g⟩ := h.exists
  have u := (rigidity (v := v) hr g.1).mp h
  obtain ⟨x,w,a,t,z⟩ := u
  refine ⟨x,t,z,?_⟩
  intro s s0 hs P hp j
  obtain ⟨c,k,rfl⟩ := from_parent hp
  simpa only [table,norm_smul,Real.norm_eq_abs,mul_pow] using fourth_rate hr t a k s0 hs

end JointReadout
