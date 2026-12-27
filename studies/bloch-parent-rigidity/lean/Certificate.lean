import Readout

/-! A finite-dimensional dual with exact primal recovery in any inner product space. -/

noncomputable section
namespace JointReadout

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : I → ℝ} {v : I → E} {x : E}

def Prob (w : I → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
def mean (v : I → E) (w : I → ℝ) : E := ∑ i, w i • v i
def score (r : I → ℝ) (v : I → E) (w : I → ℝ) : ℝ :=
  ∑ i, w i * (‖v i‖^2 - (r i)^2) - ‖mean v w‖^2

def Contact (r : I → ℝ) (v : I → E) (x : E) (w : I → ℝ) : Prop :=
  Prob w ∧ mean v w = x ∧ Fits r v x ∧ ∀ i, 0 < w i → ‖v i - x‖ = r i

variable {w : I → ℝ}

theorem parallel_axis (h : Prob w) (r : I → ℝ) (v : I → E) (x : E) :
    ∑ i, w i * (‖v i - x‖^2 - r i^2) = score r v w + ‖mean v w - x‖^2 := by
  unfold score mean
  simp only [norm_sub_sq_real, sum_inner, real_inner_smul_left]
  have e (i) : w i * (‖v i‖^2 - 2 * inner ℝ (v i) x + ‖x‖^2 - r i^2) =
      w i * (‖v i‖^2 - r i^2) - 2 * (w i * inner ℝ (v i) x) + w i * ‖x‖^2 := by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h.2]
  ring

theorem dual_gap (f : Fits r v x) (h : Prob w) :
    score r v w + ‖mean v w - x‖^2 ≤ 0 := by
  rw [← parallel_axis h]
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.1 i) ?_
  nlinarith [f i, norm_nonneg (v i - x)]

theorem prob_compact : IsCompact {w | Prob w} := by
    have closed : IsClosed {w | Prob w} := by
      have j : {w | Prob w} = (⋂ i, {p : I → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
        ext
        simp [Prob]
      rw [j]
      exact (isClosed_iInter (fun i : I => isClosed_le (continuous_const (y := (0:ℝ)))
        (continuous_apply i : Continuous (fun p : I → ℝ => p i)))).inter
        (isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
          continuous_const)
    refine (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset closed ?_
    intro p h
    exact ⟨h.1, fun i => (Finset.single_le_sum (f := p) (fun j _ => h.1 j)
      (Finset.mem_univ i)).trans_eq h.2⟩

theorem maximum (r : I → ℝ) (v : I → E) :
    ∃ w, Prob w ∧ ∀ p, Prob p → score r v p ≤ score r v w := by
  have cp := prob_compact
  have ne : Set.Nonempty {w | Prob w} := ⟨Pi.single (0:I) 1, by
    simp [Prob, Pi.single_apply]
    intro i
    split <;> norm_num⟩
  have c : Continuous (score r v) := by
    unfold score mean
    exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)).sub
      ((continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)).norm.pow 2)
  obtain ⟨w,hw,e⟩ := cp.exists_isMaxOn ne c.continuousOn
  exact ⟨w,hw,fun _ hp => e hp⟩

theorem move_score (r : I → ℝ) (v : I → E) (w : I → ℝ) (i : I) (s : ℝ) :
    let p := (1-s) • w + s • Pi.single i (1:ℝ)
    score r v p - score r v w =
      s * (‖v i - mean v w‖^2 - r i^2 - score r v w - s * ‖v i - mean v w‖^2) := by
  let p := (1-s) • w + s • Pi.single i (1:ℝ)
  have a : mean v p = (1-s) • mean v w + s • v i := by
    simp [mean,p,Pi.single_apply,add_smul,mul_smul,ite_smul,Finset.sum_add_distrib,
      ← Finset.smul_sum]
  have b : ∀ g : I → ℝ, ∑ j, p j * g j = (1-s) * (∑ j, w j * g j) + s * g i := by
    intro g
    simp [p,Pi.single_apply, add_mul, mul_assoc, ite_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum]
  change score r v p - _ = _
  unfold score
  rw [a,b (fun i => ‖v i‖^2 - r i^2)]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (v i) (mean v w)]
  ring

theorem recover (h : Prob w) (opt : ∀ p, Prob p → score r v p ≤ score r v w) (i : I) :
    ‖v i - mean v w‖^2 - r i^2 ≤ score r v w := by
  let z := ‖v i - mean v w‖^2
  let u := z - r i^2 - score r v w
  by_contra! e
  have u0 : 0 < u := sub_pos.mpr e
  have z0 : 0 ≤ z := sq_nonneg _
  let s := u / (u + z)
  have d := add_pos_of_pos_of_nonneg u0 z0
  have s0 : 0 < s := div_pos u0 d
  have s1 : s ≤ 1 := (div_le_one d).mpr (by linarith)
  have hp : Prob ((1-s) • w + s • Pi.single i (1:ℝ)) :=
    by
      constructor
      · intro j
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr s1) (h.1 j))
          (mul_nonneg s0.le (show (0:ℝ) ≤ (Pi.single i 1 : I → ℝ) j by
            rw [Pi.single_apply]; split <;> norm_num))
      · simp [Pi.single_apply,Finset.sum_add_distrib, ← Finset.mul_sum,h.2]
  have a := sub_nonpos.mpr (opt _ hp)
  rw [move_score] at a
  have su : s * z < u := by
    unfold s
    rw [div_mul_eq_mul_div, div_lt_iff₀ d]
    nlinarith
  exact (mul_pos s0 (sub_pos.mpr su)).not_ge a

theorem certificate (hr : ∑ i, r i = 1) (nr : ∀ i, 0 ≤ r i) :
    (∃ P, Parent r (contrast v) P) ↔ ∀ w, Prob w → score r v w ≤ 0 := by
  rw [balls hr]
  constructor
  · rintro ⟨x,f⟩ w h
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (dual_gap f h)
  intro bound
  obtain ⟨w,h,opt⟩ := maximum r v
  refine ⟨mean v w, fun i => ?_⟩
  nlinarith [(recover h opt i).trans (bound w h), nr i]

end JointReadout
