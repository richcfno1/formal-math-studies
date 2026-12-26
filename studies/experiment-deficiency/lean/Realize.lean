import Layers
import Mathlib.Algebra.Group.Fin.Basic

/-! Realization on at most n(n+1) signals by cyclic relabeling. -/
namespace RankRisk
open Finset
noncomputable section
variable {n : ℕ} [NeZero n] {Y : Type} [Fintype Y]

def orbit (w : Y → ℝ) (p : Y → Fin n → ℝ) (hw : Prob w) (hp : ∀ y, Ranked (p y)) :
    Experiment n (Y × Fin n) where
  w z := w z.1 * u n
  p z := p z.1
  rank z := Equiv.addLeft z.2
  mass := by
    refine ⟨fun z => mul_nonneg (hw.1 _) flat_pos.le, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, flat_sum, mul_one, hw.2]
  ordered z := hp z.1
  prior i := by
    rw [Fintype.sum_prod_type]
    have he (y : Y) : ∑ j : Fin n, p y (Equiv.addLeft j i) = 1 :=
      (Equiv.sum_comp (Equiv.addRight i) (p y)).trans (hp y).1.2
    simp only [← mul_sum, he, mul_one, ← sum_mul, hw.2, one_mul]

theorem orbit_cost {w : Y → ℝ} {p : Y → Fin n → ℝ} (hw : Prob w) (hp : ∀ y, Ranked (p y))
    (F : (Fin n → ℝ) → ℝ) : cost (orbit w p hw hp) F = ∑ y, w y * F (p y) := by
  rw [cost, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [orbit]
  rw [← sum_mul, ← mul_sum, flat_sum, mul_one]

def weights (m : Fin n → ℝ) (t : ℝ) : Option (Fin n) → ℝ
  | none => 1 - t
  | some j => t * layer m j

def shapes (m : Fin n → ℝ) : Option (Fin n) → Fin n → ℝ
  | none => m
  | some j => vertex j

variable {m : Fin n → ℝ} {t : ℝ}

omit [NeZero n] in
theorem weights_prob (hm : Ranked m) (ht : 0 ≤ t) (hu : t ≤ 1) : Prob (weights m t) := by
  constructor
  · rintro (_|j)
    · exact sub_nonneg.mpr hu
    · exact mul_nonneg ht (layer_nonneg hm _)
  · rw [Fintype.sum_option]
    simp only [weights, ← mul_sum, (layer_prob hm).2, mul_one]
    ring

omit [NeZero n] in
theorem shapes_ranked (hm : Ranked m) : ∀ j, Ranked (shapes m j)
  | none => hm
  | some j => vertex_ranked j

def realize (hm : Ranked m) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Experiment n (Option (Fin n) × Fin n) :=
  orbit _ _ (weights_prob hm ht hu) (shapes_ranked hm)

theorem realize_cost (hm : Ranked m) (ht : 0 ≤ t) (hu : t ≤ 1) (F : (Fin n → ℝ) → ℝ) :
    cost (realize hm ht hu) F = (1-t) * F m + t * ceiling F m := by
  rw [realize, orbit_cost, Fintype.sum_option]
  simp only [weights, shapes, ceiling, mul_sum, mul_assoc]

theorem realize_profile (hm : Ranked m) (ht : 0 ≤ t) (hu : t ≤ 1) :
    profile (realize hm ht hu) = m := by
  funext i
  have he := realize_cost hm ht hu (fun p => p i)
  rw [ceiling, mixture] at he
  exact he.trans (by ring)

theorem segment {a b c : ℝ} (ha : a ≤ c) (hb : c ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t) * a + t * b = c := by
  rcases ha.eq_or_lt with h | h
  · exact ⟨0,le_rfl,zero_le_one,by simp [h]⟩
  have hd := sub_pos.mpr (h.trans_le hb)
  refine ⟨(c-a)/(b-a), div_nonneg (sub_nonneg.mpr ha) hd.le,
    (div_le_iff₀ hd).mpr (by linarith), ?_⟩
  field_simp
  ring

/-- One pair of endpoint experiments works for all convex functionals at once. -/
theorem convex_range {F : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ {p | Ranked p} F) (c : ℝ) :
    (∃ E : Experiment n (Option (Fin n) × Fin n), profile E = m ∧ cost E F = c) ↔
      Ranked m ∧ F m ≤ c ∧ c ≤ ceiling F m := by
  constructor
  · rintro ⟨E,rfl,rfl⟩
    exact ⟨profile_ranked E,convex_bounds E hf⟩
  · rintro ⟨hm,ha,hb⟩
    obtain ⟨t,ht,hu,he⟩ := segment ha hb
    exact ⟨realize hm ht hu,realize_profile hm ht hu,(realize_cost hm ht hu F).trans he⟩

end
end RankRisk
