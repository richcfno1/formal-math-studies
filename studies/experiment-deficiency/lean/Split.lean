import Collision
import Mathlib.Tactic.LinearCombination

/-! Pythagorean decomposition at a fixed list size. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} [NeZero n] {Y : Type} [Fintype Y] {m : Fin n → ℝ}

def gain (m : Fin n → ℝ) (S : Finset (Fin n)) := ∑ i ∈ S, (m i - u n)

def score (n k : ℕ) (d : ℝ) := u n + d^2 / k + d^2 / (n-k : ℕ)

def ideal (S : Finset (Fin n)) (d : ℝ) (i : Fin n) :=
  if i ∈ S then u n + d / S.card else u n - d / Sᶜ.card

def Prefix (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i j, i ≤ j → j ∈ S → i ∈ S

variable {S : Finset (Fin n)} {d : ℝ}

theorem flat_mul : (n : ℝ) * u n = 1 := by simpa using (flat_sum (n := n))

theorem card_id (S : Finset (Fin n)) :
    (S.card : ℝ) * u n + Sᶜ.card * u n = 1 := by
  simpa [flat_mul] using S.sum_add_sum_compl (fun _ => u n)

omit [NeZero n] in
theorem gain_formula (S : Finset (Fin n)) (m : Fin n → ℝ) :
    gain m S = (∑ i ∈ S, m i) - S.card * u n := by
  simp [gain,sum_sub_distrib]

theorem gain_masses (hm : Prob m) (he : gain m S = d) :
    (∑ i ∈ S, m i) = S.card * u n + d ∧
    (∑ i ∈ Sᶜ, m i) = Sᶜ.card * u n - d := by
  rw [gain_formula] at he
  constructor <;> linarith [card_id S, S.sum_add_sum_compl m, hm.2]

theorem gain_cap (hm : Prob m) (he : gain m S = d) : d ≤ Sᶜ.card * u n := by
  have h := (gain_masses hm he).2
  exact sub_nonneg.mp (h ▸ sum_nonneg (s := Sᶜ) (f := m) fun _ _ => hm.1 _)

omit [NeZero n] in
theorem split_sum {f : Fin n → ℝ} (S : Finset (Fin n)) (a b : ℝ) :
    (∑ i, f i * (if i ∈ S then a else b)) =
      (∑ i ∈ S, f i) * a + (∑ i ∈ Sᶜ, f i) * b := by
  rw [← S.sum_add_sum_compl, sum_mul, sum_mul]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by rw [ite_eq_left hi])
    (sum_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi)])

omit [NeZero n] in
theorem part_pos (hs : Prefix S) : (0 : ℝ) < S.card ∧ (0 : ℝ) < Sᶜ.card :=
  ⟨Nat.cast_pos.mpr (card_pos.mpr hs.1), Nat.cast_pos.mpr (card_pos.mpr hs.2.1)⟩

omit [NeZero n] in
theorem ideal_masses (hs : Prefix S) (d : ℝ) :
    (∑ i ∈ S, ideal S d i) = S.card * u n + d ∧
    (∑ i ∈ Sᶜ, ideal S d i) = Sᶜ.card * u n - d := by
  obtain ⟨ha,hb⟩ := part_pos hs
  constructor
  · rw [sum_eq_card_nsmul (b := u n + d / S.card) (fun i hi => by simp [ideal,hi]), nsmul_eq_mul,
      mul_add,mul_div_cancel₀ _ ha.ne']
  · rw [sum_eq_card_nsmul (b := u n - d / Sᶜ.card)
      (fun i hi => by simp [ideal,mem_compl.mp hi]), nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hb.ne']

theorem ideal_ranked (hs : Prefix S) (hd : 0 ≤ d) (hu : d ≤ Sᶜ.card * u n) :
    Ranked (ideal S d) := by
  have ha := div_nonneg hd (part_pos hs).1.le
  have hb := div_nonneg hd (part_pos hs).2.le
  have hc : d / Sᶜ.card ≤ u n := (div_le_iff₀ (part_pos hs).2).mpr (by linarith)
  refine ⟨⟨fun i => ?_, ?_⟩, fun i j hij => ?_⟩
  · unfold ideal; split <;> linarith [flat_pos (n := n)]
  · rw [← S.sum_add_sum_compl, (ideal_masses hs d).1, (ideal_masses hs d).2]
    linarith [card_id S]
  · by_cases h : j ∈ S
    · simp [ideal,h,hs.2.2 i j hij h]
    · simp only [ideal, ite_eq_right h]; split <;> linarith

theorem ideal_dot (hs : Prefix S) (d : ℝ) (m : Fin n → ℝ)
    (h1 : (∑ i ∈ S, m i) = S.card * u n + d)
    (h2 : (∑ i ∈ Sᶜ, m i) = Sᶜ.card * u n - d) :
    (∑ i, m i * ideal S d i) = score n S.card d := by
  obtain ⟨ha,hb⟩ := part_pos hs
  unfold ideal score
  rw [split_sum, h1, h2, show n - S.card = Sᶜ.card by simp [card_compl]]
  have e := card_id S
  field_simp
  linear_combination (S.card : ℝ) * Sᶜ.card * u n * e

theorem energy_ideal (hs : Prefix S) (d : ℝ) : energy (ideal S d) = score n S.card d := by
  simp only [energy,sq]
  exact ideal_dot hs d _ (ideal_masses hs d).1 (ideal_masses hs d).2

theorem split_identity (E : Experiment n Y) (hs : Prefix S) (he : gain (profile E) S = d) :
    cost E energy = score n S.card d + variance E (ideal S d) := by
  obtain ⟨h1,h2⟩ := gain_masses (profile_ranked E).1 he
  rw [variance_expansion, energy_ideal hs, ideal_dot hs d _ h1 h2]
  ring

end
end RankRisk
