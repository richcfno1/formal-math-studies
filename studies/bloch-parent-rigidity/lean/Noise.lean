import Pinned

/-! An exact weighted identity for loss in each exposed direction. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

variable {s : ℝ} {w : I → ℝ} {c : Chart E}

theorem center_drift (a : Contact r v x w) (g : Good r (dimmed s v) c) :
    ‖s • x - c.x‖^2 ≤ (1-s^2) * cost r w := by
  have e := dual_gap (fits g) a.1
  have j : mean (dimmed s v) w = s • x := by
    rw [← a.2.1]
    unfold mean dimmed
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
  have k : spread v w = cost r w := by
    have u := scale_score 1 v r w
    have id : dimmed 1 v = v := by funext; simp [dimmed]
    rw [id,contact_zero a,one_pow,one_mul] at u
    exact sub_eq_zero.mp u.symm
  rw [scale_score,k,j] at e
  linarith

def loss (r : I → ℝ) (v : I → E) (x : E) (s : ℝ) (c : Chart E) (i : I) :=
  r i - inner ℝ (dimmed s v i - c.x) (ray r v x i)

theorem loss_nonneg (hr : ∀ i, 0 < r i) (t : Tight r v x)
    (g : Good r (dimmed s v) c) (i : I) : 0 ≤ loss r v x s c i :=
  sub_nonneg.mpr ((projection (ray_unit hr t i) _).trans (fits g i))

theorem loss_formula (hr : ∀ i, 0 < r i) (t : Tight r v x) (s : ℝ) (c : Chart E) (i : I) :
    loss r v x s c i = (1-s)*r i + inner ℝ (c.x - s • x) (ray r v x i) := by
  unfold loss dimmed
  rw [show s • v i - c.x = s • (v i-x) - (c.x - s • x) by module,
    inner_sub_left,real_inner_smul_left,ray_normal hr t]
  ring

theorem loss_budget (hr : ∀ i, 0 < r i) (t : Tight r v x)
    (a : Contact r v x w) (s : ℝ) (c : Chart E) :
    ∑ i, w i * (r i * loss r v x s c i) = (1-s) * cost r w := by
  let y := c.x - s • x
  have e (i : I) : w i * (r i * loss r v x s c i) =
      (1-s) * (w i * r i^2) + inner ℝ y (w i • (v i - x)) := by
    rw [loss_formula hr t,ray,real_inner_smul_right,real_inner_smul_right]
    unfold y
    field_simp [(hr i).ne']
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
    smul_sub,Finset.sum_sub_distrib, ← Finset.sum_smul,a.1.2,one_smul]
  rw [show ∑ i, w i • v i = x from a.2.1,sub_self,inner_zero_right,add_zero]
  rfl

omit [InnerProductSpace ℝ E] in
theorem four_sq (y : I → E) : ‖∑ i, y i‖^2 ≤ 4 * ∑ i, ‖y i‖^2 := by
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ y) 2
  refine e.trans ?_
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  linarith only [sq_nonneg (‖y 0‖-‖y 1‖),sq_nonneg (‖y 0‖-‖y 2‖),
    sq_nonneg (‖y 0‖-‖y 3‖),sq_nonneg (‖y 1‖-‖y 2‖),sq_nonneg (‖y 1‖-‖y 3‖),
    sq_nonneg (‖y 2‖-‖y 3‖)]

theorem imbalance (hr : ∀ i, 0 < r i) (t : Tight r v x)
    (g : Good r (dimmed s v) c) :
    ‖c.t • ∑ i, ray r v x i‖^2 ≤ 16 * ∑ i, r i * loss r v x s c i := by
  have e := four_sq (fun i => c.b i - c.t • ray r v x i)
  rw [Finset.sum_sub_distrib,g.2.1,zero_sub,norm_neg,← Finset.smul_sum] at e
  refine e.trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := ray_error (ray_unit hr t i) (g.2.2 i)
  unfold loss
  linarith only [h]

theorem strict_rate (hr : ∀ i, 0 < r i) (t : Tight r v x)
    (a : Contact r v x w) (g : Good r (dimmed s v) c)
    {m : ℝ} (hm : 0 ≤ m) (hw : ∀ i, m ≤ w i) :
    m * ‖c.t • ∑ i, ray r v x i‖^2 ≤ 16 * ((1-s) * cost r w) := by
  refine (mul_le_mul_of_nonneg_left (imbalance hr t g) hm).trans ?_
  rw [← loss_budget hr t a s c,mul_left_comm, Finset.mul_sum (a := m)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (hw i) (mul_nonneg (hr i).le (loss_nonneg hr t g i)))) (by norm_num)

end JointReadout
