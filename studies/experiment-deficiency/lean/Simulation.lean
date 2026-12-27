import Experiment

/-! Optimal output laws for simulation by a state-independent randomizer. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

/-- Total variation from the joint law obtained by ignoring the state. -/
def loss (J : Fin n → Y → ℝ) (q : Y → ℝ) : ℝ :=
  (∑ i, ∑ y, |J i y - u n * q y|) / 2

def deficiency (m : Fin n → ℝ) : ℝ := ∑ i, max (m i - u n) 0

def Bracket (E : Experiment n Y) (q : Y → ℝ) : Prop :=
  ∀ i y, (u n ≤ profile E i → u n * q y ≤ col E y i) ∧
    (profile E i ≤ u n → col E y i ≤ u n * q y)

theorem pos_balance (v : Y → ℝ) :
    max (∑ y, v y) 0 ≤ ∑ y, max (v y) 0 :=
  max_le (sum_le_sum fun _ _ => le_max_left _ _) (sum_nonneg fun _ _ => le_max_right _ _)

theorem pos_exact (v : Y → ℝ) :
    max (∑ y, v y) 0 = ∑ y, max (v y) 0 ↔
    ∀ y, (0 ≤ ∑ z, v z → 0 ≤ v y) ∧ (∑ z, v z ≤ 0 → v y ≤ 0) := by
  constructor
  · intro he y
    constructor
    · intro hp
      rw [max_eq_left hp] at he
      exact (le_max_right _ _).trans_eq
        ((sum_eq_sum_iff_of_le (fun i _ => le_max_left (v i) 0)).mp he y (mem_univ _)).symm
    · intro hn
      rw [max_eq_right hn] at he
      exact (le_max_left _ _).trans_eq
        ((sum_eq_zero_iff_of_nonneg (fun i _ => le_max_right (v i) 0)).mp he.symm y (mem_univ _))
  · intro h
    rcases le_total 0 (∑ i, v i) with hp | hn
    · rw [max_eq_left hp]
      exact sum_congr rfl fun i _ => (max_eq_left ((h i).1 hp)).symm
    · rw [max_eq_right hn]
      exact (sum_eq_zero fun i _ => max_eq_right ((h i).2 hn)).symm

theorem ranked_loss (E : Experiment n Y) {q : Y → ℝ} (hq : Prob q) :
    loss (joint E) q = ∑ i, ∑ y, max (col E y i - u n * q y) 0 := by
  have hzero : ∑ i, ∑ y, (joint E i y - u n * q y) = 0 := by
    simp only [sum_sub_distrib, ← mul_sum, hq.2, (valid_joint E).2, mul_one, sub_self, sum_const_zero]
  have h (a : ℝ) : |a| = 2 * max a 0 - a := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, max_eq_left ha]; ring
    · rw [abs_of_nonpos ha, max_eq_right ha]; ring
  unfold loss
  simp only [h, sum_sub_distrib, ← mul_sum]
  simp only [sum_sub_distrib, ← mul_sum] at hzero
  rw [hzero, sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sum_comm, sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset Y))]
  exact sum_congr rfl fun y _ => Equiv.sum_comp (E.rank y) (fun i => max (col E y i - u n * q y) 0)

theorem rank_bound (E : Experiment n Y) {q : Y → ℝ} (hq : Prob q) (i : Fin n) :
    max (profile E i - u n) 0 ≤ ∑ y, max (col E y i - u n * q y) 0 := by
  have h := pos_balance (fun y => col E y i - u n * q y)
  simpa only [sum_sub_distrib, ← mul_sum, hq.2, mul_one, profile] using h

theorem sim_lower (E : Experiment n Y) {q : Y → ℝ} (hq : Prob q) :
    deficiency (profile E) ≤ loss (joint E) q := by
  rw [ranked_loss E hq]
  exact sum_le_sum fun i _ => rank_bound E hq i

theorem sim_eq (E : Experiment n Y) {q : Y → ℝ} (hq : Prob q) :
    loss (joint E) q = deficiency (profile E) ↔ Bracket E q := by
  rw [ranked_loss E hq, eq_comm, deficiency, sum_eq_sum_iff_of_le (fun i _ => rank_bound E hq i)]
  simp only [mem_univ, forall_true_left, Bracket]
  refine forall_congr' fun i => ?_
  simpa only [sum_sub_distrib, ← mul_sum, hq.2, mul_one, sub_nonneg, sub_nonpos, profile] using
    pos_exact (fun y => col E y i - u n * q y)

theorem interpolate {a b : Y → ℝ} (hn : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ b i)
    (ha : ∑ i, a i ≤ 1) (hb : 1 ≤ ∑ i, b i) :
    ∃ q, Prob q ∧ ∀ i, a i ≤ q i ∧ q i ≤ b i := by
  rcases ha.eq_or_lt with e | he
  · exact ⟨a, ⟨hn,e⟩,fun i => ⟨le_rfl,hle i⟩⟩
  let t := (1 - ∑ i, a i) / ((∑ i, b i) - ∑ i, a i)
  have hd := sub_pos.mpr (he.trans_le hb)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hu : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have h (i : Y) : 0 ≤ t * (b i - a i) := mul_nonneg ht (sub_nonneg.mpr (hle i))
  refine ⟨fun i => a i + t * (b i - a i), ⟨fun i => add_nonneg (hn i) (h i), ?_⟩, fun i => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    unfold t
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  · exact ⟨le_add_of_nonneg_right (h i), by
      linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (hle i))]⟩

end
end RankRisk
