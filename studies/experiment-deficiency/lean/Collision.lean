import Threshold
import Realize

/-! Collision probability at a prescribed mean posterior rank vector. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

def energy (p : Fin n → ℝ) : ℝ := ∑ i, (p i)^2

def variance (E : Experiment n Y) (a : Fin n → ℝ) : ℝ :=
  ∑ y, E.w y * ∑ i, (E.p y i - a i)^2

theorem variance_nonneg (E : Experiment n Y) (a : Fin n → ℝ) :
    0 ≤ variance E a :=
  sum_nonneg fun y _ => mul_nonneg (E.mass.1 y) (sum_nonneg fun _ _ => sq_nonneg _)

theorem variance_zero (E : Experiment n Y) (a : Fin n → ℝ) :
    variance E a = 0 ↔ ∀ y, 0 < E.w y → E.p y = a := by
  rw [variance, sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (E.mass.1 y) (sum_nonneg fun _ _ => sq_nonneg _))]
  constructor
  · intro h y hy
    have h0 := (mul_eq_zero.mp (h y (mem_univ _))).resolve_left hy.ne'
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 i (mem_univ _)))
  · intro h y _
    rcases (E.mass.1 y).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · simp [h y hp]

theorem variance_expansion (E : Experiment n Y) (a : Fin n → ℝ) :
    variance E a = cost E energy + energy a - 2 * ∑ i, profile E i * a i := by
  have he (y : Y) (i : Fin n) :
      E.w y * (E.p y i - a i)^2 =
      E.w y * (E.p y i)^2 + E.w y * (a i)^2 - 2 * (col E y i * a i) := by
    unfold col; ring
  simp only [variance, mul_sum, he, sum_sub_distrib, sum_add_distrib]
  simp only [cost, energy, profile, sum_mul, mul_sum]
  rw [sum_comm (f := fun y i => E.w y * (a i)^2)]
  simp only [← sum_mul, E.mass.2, one_mul]
  rw [sum_comm (f := fun y i => 2 * (col E y i * a i))]

theorem collision_lower (E : Experiment n Y) :
    cost E energy = energy (profile E) + variance E (profile E) := by
  rw [variance_expansion]
  simp only [energy, sq]
  ring

variable [NeZero n]

theorem energy_le {m : Fin n → ℝ} (hm : Ranked m) : energy m ≤ m 0 := by
  calc
    _ ≤ ∑ i, m i * m 0 := sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hm.2 (Fin.zero_le i)) (hm.1.1 i)
    _ = _ := by rw [← sum_mul, hm.1.2, one_mul]

theorem energy_eq {m : Fin n → ℝ} (hm : Ranked m) :
    energy m = m 0 ↔ ∀ i, m i = 0 ∨ m i = m 0 := by
  have hg : ∑ i, m i * m 0 = m 0 := by rw [← sum_mul, hm.1.2, one_mul]
  have hh (i : Fin n) (_ : i ∈ univ) : m i ^ 2 ≤ m i * m 0 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hm.2 (Fin.zero_le i)) (hm.1.1 i)
  rw [energy, ← hg, sum_eq_sum_iff_of_le hh, hg]
  simp only [mem_univ, forall_true_left, sq, mul_eq_mul_left_iff, or_comm]

theorem collision_upper (E : Experiment n Y) : cost E energy ≤ profile E 0 :=
  sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (energy_le (E.ordered y)) (E.mass.1 y))

theorem collision_upper_eq (E : Experiment n Y) :
    cost E energy = profile E 0 ↔ ∀ y, 0 < E.w y → ∀ i, E.p y i = 0 ∨ E.p y i = E.p y 0 := by
  unfold cost profile col
  rw [sum_eq_sum_iff_of_le (fun y _ => mul_le_mul_of_nonneg_left (energy_le (E.ordered y)) (E.mass.1 y))]
  constructor
  · intro h y hy
    exact (energy_eq (E.ordered y)).mp (mul_left_cancel₀ hy.ne' (h y (mem_univ _)))
  · intro h y _
    rcases (E.mass.1 y).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    rw [(energy_eq (E.ordered y)).mpr (h y hp)]

theorem vertex_energy (j : Fin n) : energy (vertex j) = vertex j 0 := by
  apply (energy_eq (vertex_ranked j)).mpr
  intro i
  simp only [vertex, Fin.zero_le, ite_true]
  split <;> simp

theorem collision_range {m : Fin n → ℝ} (c : ℝ) :
    (∃ E : Experiment n (Option (Fin n) × Fin n), profile E = m ∧ cost E energy = c) ↔
      Ranked m ∧ energy m ≤ c ∧ c ≤ m 0 := by
  constructor
  · rintro ⟨E,rfl,rfl⟩
    refine ⟨profile_ranked E, ?_, collision_upper E⟩
    rw [collision_lower]; exact le_add_of_nonneg_right (variance_nonneg E _)
  · rintro ⟨hm,ha,hb⟩
    obtain ⟨t,ht,hu,he⟩ := segment ha hb
    refine ⟨realize hm ht hu,realize_profile hm ht hu,?_⟩
    rw [realize_cost, ceiling]
    simp_rw [vertex_energy,mixture,he]

end
end RankRisk
