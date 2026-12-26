import Frontier

/-! A dual witness using ordinary list rewards. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} [NeZero n] {Y : Type} [Fintype Y]

/-- Gain using the action indicated by the observation. -/
def reward (J G : Fin n → Y → ℝ) : ℝ := ∑ i, ∑ y, J i y * G i y

/-- Upper bound on the prior payoff of every available action. -/
def Game (G : Fin n → Y → ℝ) (b : ℝ) : Prop :=
  (∀ i y, 0 ≤ G i y ∧ G i y ≤ 1) ∧ ∀ y, ∑ i, u n * G i y ≤ b

def listReward (E : Experiment n Y) (S : Finset (Fin n)) (i : Fin n) (y : Y) : ℝ :=
  if E.rank y i ∈ S then 1 else 0

omit [NeZero n] in
theorem gain_le_loss {G J : Fin n → Y → ℝ} {q : Y → ℝ} {b : ℝ}
    (hJ : Joint J) (hg : Game G b) (hq : Prob q) :
    reward J G - b ≤ loss J q := by
  have h0 : ∑ i, ∑ y, (J i y - u n * q y) = 0 := by
    simp only [sum_sub_distrib, ← mul_sum, hq.2, hJ.2, mul_one, sub_self, sum_const_zero]
  have hp : ∑ i, ∑ y, u n * q y * G i y ≤ b := by
    rw [sum_comm]
    calc
      _ = ∑ y, q y * ∑ i, u n * G i y := by
        simp only [mul_sum, mul_assoc, mul_left_comm]
      _ ≤ ∑ y, q y * b := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg.2 _) (hq.1 _)
      _ = b := by rw [← sum_mul, hq.2, one_mul]
  have hh (i : Fin n) (y : Y) :
      2 * (J i y * G i y - u n * q y * G i y) - (J i y - u n * q y) ≤
        |J i y - u n * q y| := by
    rcases le_total (J i y) (u n * q y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonneg_right h (hg.1 i y).1]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left (hg.1 i y).2 (sub_nonneg.mpr h)]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun y _ => hh i y
  simp only [sum_sub_distrib, ← mul_sum] at h h0
  unfold reward loss
  linarith

omit [NeZero n] in
theorem list_game (E : Experiment n Y) (S : Finset (Fin n)) :
    Game (listReward E S) (S.card * u n) := by
  constructor
  · intro i y; unfold listReward; split <;> simp
  intro y
  apply le_of_eq
  rw [← mul_sum]
  have he := Equiv.sum_comp (E.rank y) (fun i => if i ∈ S then (1 : ℝ) else 0)
  unfold listReward
  rw [he]
  simp [mul_comm]

omit [NeZero n] in
theorem list_payoff (E : Experiment n Y) (S : Finset (Fin n)) :
    reward (joint E) (listReward E S) - S.card * u n = gain (profile E) S := by
  rw [gain_formula, reward, sum_comm]
  unfold profile
  rw [sum_comm (s := S)]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have he := Equiv.sum_comp (E.rank y) (fun i => if i ∈ S then col E y i else 0)
  simpa [joint,listReward,col,mul_ite, sum_ite_mem] using he

/-- One list game attains the upper bound for all bounded decision problems. -/
theorem duality (E : Experiment n Y) :
    (∀ G b, Game G b → reward (joint E) G - b ≤ deficiency (profile E)) ∧
    (∃ S : Finset (Fin n), Game (listReward E S) (S.card * u n) ∧
      reward (joint E) (listReward E S) - S.card * u n = deficiency (profile E)) := by
  obtain ⟨q,hq,he⟩ := (exact_simulator E).1
  refine ⟨fun _ _ hg => (gain_le_loss (valid_joint E) hg hq).trans_eq he,
    above (profile E),list_game _ _,?_⟩
  exact (list_payoff E _).trans (deficiency_sum _).symm

end
end RankRisk
