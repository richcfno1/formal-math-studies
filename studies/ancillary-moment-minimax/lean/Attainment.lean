import Robust

/-! Compactness makes failure of the extension criterion a strict minimax gap. -/

noncomputable section
namespace Ancillary

open Set Finset

variable {I J : Type} [Fintype I] [Fintype J]

def clip (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem clip_mem (y : ℝ) : clip y ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_risk (n : ℕ) (d : ℕ → ℝ) {x : ℝ} (l : -1 ≤ x) (r : x ≤ 1) :
    risk n (fun k => clip (d k)) x ≤ risk n d x := by
  have a (k : ℕ) : (clip (d k) - x)^2 ≤ (d k - x)^2 := by
    rcases le_or_gt (d k) (-1) with z|z
    · rw [clip, max_eq_left ((min_le_right _ _).trans z)]
      nlinarith
    rcases le_or_gt (d k) 1 with y|y
    · rw [clip,min_eq_right y,max_eq_right z.le]
    · rw [clip,min_eq_left y.le,max_eq_right (by norm_num)]
      nlinarith
  unfold risk
  generalize (0 : ℕ) = j
  induction n generalizing j with
  | zero => exact a j
  | succ n ih =>
    simp only [mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih j) (by linarith))
      (mul_le_mul_of_nonneg_left (ih _) (by linarith))

theorem risk_continuous {T : Type} [TopologicalSpace T] (n : ℕ) (x : ℝ)
    (d : T → ℕ → ℝ) (h : ∀ k, Continuous fun y => d y k) :
    Continuous fun y => risk n (d y) x := by
  unfold risk
  generalize (0 : ℕ) = j
  induction n generalizing j with
  | zero => exact ((h j).sub continuous_const).pow 2
  | succ n ih =>
    exact (continuous_const.mul (ih j)).add (continuous_const.mul (ih (j+1)))

variable {N : I → ℕ} {M : J → ℕ} {p : I → ℝ} {A : J → I → ℝ}

theorem controls_clip {d : I → ℕ → ℝ} {e : J → ℕ → ℝ} {L : ℝ}
    (h : Controls N M p A d e L) :
    Controls N M p A (fun i k => clip (d i k)) (fun j k => clip (e j k)) L := by
  intro x l r u g
  refine le_trans ?_ (h x l r u g)
  exact add_le_add
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (clip_risk _ _ l r) (g.1 i))
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (clip_risk _ _ l r) (g.2 j))

theorem zero_controls (N : I → ℕ) (M : J → ℕ) (hp : ∑ i, p i = 1)
    (hA : ∀ j, ∑ i, A j i = 1) : Controls N M p A 0 0 1 := by
  intro x l r u _
  have g : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  have b := total_mass u hp hA
  simp only [pay,mix,risk,Pi.zero_apply,zero_sub,neg_sq,mean_const,← sum_mul,← add_mul,b,one_mul]
  exact g

theorem closed_controls (N : I → ℕ) (M : J → ℕ) (p : I → ℝ) (A : J → I → ℝ) :
    IsClosed {y : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ) | Controls N M p A y.2.1 y.2.2 y.1} := by
  unfold Controls
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le ?_ continuous_fst
  unfold pay mix
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (risk_continuous (N i) x (fun y : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ) => y.2.1 i) fun k => by fun_prop)
  · exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (risk_continuous (M j) x (fun y : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ) => y.2.2 j) fun k => by fun_prop)

def Optimal (N : I → ℕ) (M : J → ℕ) (p : I → ℝ) (A : J → I → ℝ) (R : ℝ) : Prop :=
  Achieves N M p A R ∧ ∀ L, Achieves N M p A L → R ≤ L

theorem optimum_exists (N : I → ℕ) (M : J → ℕ) (hp : ∀ i, 0 < p i)
    (hs : ∑ i, p i = 1) (hA : ∀ j, ∑ i, A j i = 1) :
    ∃ R, Optimal N M p A R := by
  let lo : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ) := (0,fun _ _ => -1,fun _ _ => -1)
  let hi : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ) := (1,fun _ _ => 1,fun _ _ => 1)
  let S := Icc lo hi ∩ {y : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ) | Controls N M p A y.2.1 y.2.2 y.1}
  have c : IsCompact S := isCompact_Icc.inter_right (closed_controls N M p A)
  have a : ((1,0,0) : ℝ × (I → ℕ → ℝ) × (J → ℕ → ℝ)) ∈ S := by
    exact ⟨⟨⟨zero_le_one,fun _ _ => neg_nonpos.mpr zero_le_one,fun _ _ => neg_nonpos.mpr zero_le_one⟩,
      ⟨le_rfl,fun _ _ => zero_le_one,fun _ _ => zero_le_one⟩⟩,zero_controls N M hs hA⟩
  obtain ⟨z,hz,m⟩ := c.exists_isMinOn ⟨_,a⟩ continuous_fst.continuousOn
  have mn : ∀ y ∈ S, z.1 ≤ y.1 := fun _ hy => m hy
  refine ⟨z.1,⟨z.2.1,z.2.2,hz.2⟩,?_⟩
  rintro L ⟨d,e,g⟩
  rcases le_total 1 L with t|t
  · exact (mn _ a).trans t
  have b := g 0 (by norm_num) (by norm_num) 0 (zero_law hp A)
  rw [pay_zero] at b
  have y : 0 ≤ L := (mix_nonneg (fun i => (hp i).le) (fun i =>
    risk_nonneg (N i) (d i) (x := 0) (by norm_num) (by norm_num))).trans b
  exact mn (L,fun i k => clip (d i k),fun j k => clip (e j k))
    ⟨⟨⟨y,fun _ _ => (clip_mem _).1,fun _ _ => (clip_mem _).1⟩,
      ⟨t,fun _ _ => (clip_mem _).2,fun _ _ => (clip_mem _).2⟩⟩,controls_clip g⟩

theorem optimal_iff (hp : ∀ i, 0 < p i) {a R : ℝ} (ha : 0 < a)
    (b : Balance N p a R) (hm : ∀ j, 0 < M j) :
    Optimal N M p A R ↔ ∀ j, Feasible (M j) (P N A a j) (Q N A a j) :=
  ⟨fun h => (extension_iff hp ha b hm).mp h.1,
    fun h => ⟨(extension_iff hp ha b hm).mpr h, fun _ => value_lower hp ha b⟩⟩

theorem strict_gap (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hA : ∀ j, ∑ i, A j i = 1)
    {a R : ℝ} (ha : 0 < a) (b : Balance N p a R) (hm : ∀ j, 0 < M j)
    (h : ∃ j, ¬ Feasible (M j) (P N A a j) (Q N A a j)) :
    ∃ L, Optimal N M p A L ∧ R < L := by
  obtain ⟨L,f⟩ := optimum_exists N M hp hs hA
  obtain ⟨j,t⟩ := h
  refine ⟨L,f,lt_of_le_of_ne (value_lower hp ha b f.1) ?_⟩
  rintro rfl
  exact t (((optimal_iff hp ha b hm).mp f) j)

end Ancillary
