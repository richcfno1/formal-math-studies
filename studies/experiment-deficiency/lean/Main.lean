import Decisions
import RankEquality

/-! Theorems for unranked joint probability tables, allowing unused signals. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

def collision (J : Fin n → Y → ℝ) : ℝ :=
  ∑ y, (∑ i, (J i y)^2) / (∑ i, J i y)

def orderedCol (J : Fin n → Y → ℝ) (y : Y) : Fin n → ℝ :=
  let a := fun i => J i y
  a ∘ Tuple.sortDesc a

def meanRank (J : Fin n → Y → ℝ) (i : Fin n) := ∑ y, orderedCol J y i

theorem rank_eq (E : Experiment n Y) : meanRank (joint E) = profile E := by
  have he (y : Y) : orderedCol (joint E) y = col E y := by
    let a := fun i => joint E i y
    have hc : a ∘ (E.rank y).symm = col E y := by funext i; simp [a,joint,col]
    have ha : Antitone (a ∘ (E.rank y).symm) := hc.symm ▸ col_order E y
    exact (Tuple.unique_antitone (Tuple.antitone_sortDesc a) ha).trans hc
  funext i
  exact sum_congr rfl fun y _ => congrFun (he y) i

theorem collision_eq (E : Experiment n Y) : collision (joint E) = cost E energy := by
  refine sum_congr rfl fun y _ => ?_
  have h1 : ∑ i, joint E i y = E.w y := by
    unfold joint
    rw [← mul_sum, Equiv.sum_comp (E.rank y) (E.p y), (E.ordered y).1.2,mul_one]
  have h2 : ∑ i, (joint E i y)^2 = (E.w y)^2 * energy (E.p y) := by
    simp only [joint,mul_pow,← mul_sum]
    exact congrArg ((E.w y)^2 * ·) (Equiv.sum_comp (E.rank y) (fun i => (E.p y i)^2))
  rw [h1,h2]
  by_cases h : E.w y = 0
  · simp [h]
  field_simp

variable [NeZero n]

theorem simulator_formula {J : Fin n → Y → ℝ} (h : Joint J) (d : ℝ) :
    MinLoss J d ↔ d = ∑ i, max (meanRank J i - u n) 0 := by
  obtain ⟨E,rfl⟩ := represent h
  rw [rank_eq,minLoss_iff]
  rfl

/-- Exact three-way test at a fixed mean rank vector, with a uniform alphabet bound. -/
theorem table_region (m : Fin n → ℝ) (d c : ℝ) :
    (∃ (Y : Type) (_ : Fintype Y) (J : Fin n → Y → ℝ),
      Joint J ∧ meanRank J = m ∧ MinLoss J d ∧ collision J = c) ↔
    Ranked m ∧ d = deficiency m ∧ energy m ≤ c ∧ c ≤ m 0 := by
  constructor
  · rintro ⟨Y,inst,J,hJ,rfl,hd,rfl⟩
    obtain ⟨E,rfl⟩ := represent hJ
    rw [rank_eq,collision_eq]
    refine ⟨profile_ranked E, (minLoss_iff E d).mp hd, ?_, collision_upper E⟩
    rw [collision_lower]; exact le_add_of_nonneg_right (variance_nonneg _ _)
  · rintro ⟨hm,rfl,h1,h2⟩
    obtain ⟨E,rfl,rfl⟩ := (collision_range c).mpr ⟨hm,h1,h2⟩
    exact ⟨_,_,joint E,valid_joint E,rank_eq E,(minLoss_iff E _).mpr rfl,collision_eq E⟩

/-- A fixed signal set suffices for every pair attainable on any finite signal set. -/
theorem table_frontier (hn : 2 ≤ n) (d c : ℝ) :
    (∃ (Y : Type) (_ : Fintype Y) (J : Fin n → Y → ℝ), Joint J ∧ MinLoss J d ∧ collision J = c) ↔
      Feasible n d c := by
  constructor
  · rintro ⟨Y,inst,J,hJ,hd,rfl⟩
    obtain ⟨E,rfl⟩ := represent hJ
    rw [(minLoss_iff E d).mp hd, collision_eq]
    exact necessary hn E
  · intro h
    obtain ⟨E,he,hc⟩ := sufficient h
    exact ⟨_,_,joint E,valid_joint E,he,(collision_eq E).trans hc⟩

theorem finite_signals (h : Feasible n d c) :
    ∃ J : Fin n → Option (Fin n) × Fin n → ℝ, Joint J ∧ MinLoss J d ∧ collision J = c := by
  obtain ⟨E,he,hc⟩ := sufficient h
  exact ⟨joint E, valid_joint E,he,(collision_eq E).trans hc⟩

end
end RankRisk
