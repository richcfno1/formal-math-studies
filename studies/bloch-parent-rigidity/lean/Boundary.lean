import Certificate

/-! Contacts, strict feasibility and the sharp visibility budget. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

variable {w : I → ℝ}

theorem contact_zero (h : Contact r v x w) : score r v w = 0 := by
  have e := parallel_axis h.1 r v x
  rw [h.2.1, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at e
  rw [← e]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (h.1.1 i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
  rw [h.2.2.2 _ hp,sub_self,mul_zero]

theorem single_center (h : Contact r v x w) {y} (f : Fits r v y) : y = x := by
  have e := dual_gap f h.1
  rw [h.2.1, contact_zero h, zero_add] at e
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))))).symm

theorem zero_contact (f : Fits r v x) (h : Prob w) (e : score r v w = 0) :
    Contact r v x w := by
  have a := dual_gap f h
  rw [e,zero_add] at a
  have m := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _))))
  refine ⟨h,m,f,?_⟩
  have j := parallel_axis h r v x
  rw [m,e,sub_self,norm_zero] at j
  have b (i : I) : w i * (‖v i - x‖^2 - (r i)^2) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (h.1 i)
    nlinarith [f i,norm_nonneg (v i - x)]
  intro i hi
  have u := Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (fun i _ => b i)
  have k := u.mp (by simpa using j) i (Finset.mem_univ i)
  have z := (mul_eq_zero.mp k).resolve_left hi.ne'
  nlinarith [f i,norm_nonneg (v i - x)]

theorem alternative (f : Fits r v x) :
    (∃ w, Contact r v x w) ∨ ∃ y, ∀ i, ‖v i - y‖ < r i := by
  obtain ⟨w,hw,opt⟩ := maximum r v
  have d := dual_gap f hw
  rcases ((le_add_of_nonneg_right (sq_nonneg _)).trans d).eq_or_lt with h|h
  · exact Or.inl ⟨w,zero_contact f hw h⟩
  refine Or.inr ⟨mean v w,fun i => ?_⟩
  nlinarith [recover hw opt i, f i, norm_nonneg (v i - x)]

def cost (r w : I → ℝ) := ∑ i, w i * (r i)^2
def spread (v : I → E) (w : I → ℝ) := (∑ i, w i * ‖v i‖^2) - ‖mean v w‖^2
def dimmed (s : ℝ) (v : I → E) := fun i => s • v i

theorem scale_score (s : ℝ) (v : I → E) (r w : I → ℝ) :
    score r (dimmed s v) w = s^2 * spread v w - cost r w := by
  have e : mean (dimmed s v) w = s • mean v w := by
    unfold mean dimmed
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
  unfold score cost spread
  rw [e]
  simp only [dimmed,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_sub,
    Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [mul_left_comm (w _) (s^2)]
  ring

theorem cost_pos (hr : ∀ i, 0 < r i) (hw : Prob w) : 0 < cost r w := by
  have e : ∃ i, 0 < w i := by
    by_contra! u
    have l := Finset.sum_nonpos (s := Finset.univ) (fun i _ => u i)
    linarith [hw.2]
  obtain ⟨i,hi⟩ := e
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw.1 j) (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos hi (sq_pos_of_pos (hr i))⟩

theorem visibility (v : I → E) (hr : ∀ i, 0 < r i) (one : ∑ i, r i = 1) :
    ∃ w, Prob w ∧ ∀ s : ℝ, (∃ P, Parent r (contrast (dimmed s v)) P) ↔
      s^2 * spread v w ≤ cost r w := by
  have cp : IsCompact {w | Prob w} := prob_compact
  obtain ⟨p,hp,_⟩ := maximum r v
  have ct : Continuous (spread v) := by
    unfold spread mean
    exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)).sub
      ((continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)).norm.pow 2)
  have cr : Continuous (cost r) := continuous_finsetSum _
    (fun _ _ => (continuous_apply _).mul continuous_const)
  obtain ⟨w, hw, e⟩ := cp.exists_isMaxOn ⟨p,hp⟩
    (ct.continuousOn.div cr.continuousOn (fun _ h => (cost_pos hr h).ne'))
  refine ⟨w,hw,fun s => ?_⟩
  rw [certificate one (fun i => (hr i).le)]
  constructor
  · intro a
    simpa only [scale_score,sub_nonpos] using a w hw
  intro a q hq
  have rel : spread v q / cost r q ≤ spread v w / cost r w := e hq
  have j := (div_le_div_iff₀ (cost_pos hr hq) (cost_pos hr hw)).mp rel
  rw [scale_score,sub_nonpos]
  apply le_of_mul_le_mul_right _ (cost_pos hr hw)
  linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg s),
    mul_le_mul_of_nonneg_right a (cost_pos hr hq).le]

end JointReadout
