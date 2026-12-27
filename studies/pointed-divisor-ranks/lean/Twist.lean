import Reflection

/-!
Finite conjugacy between threshold scores and ranks sampled by adding or
subtracting whole bundles at one marked vertex.
-/

namespace Bundle
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D D' : V → ℤ} {m k t : ℤ}

def twist (D : V → ℤ) (w : V) (z : ℤ) := D + fun i => z * unitAt w i

omit [Fintype V] in
theorem twist_add (D : V → ℤ) (w : V) (a b : ℤ) :
    twist (twist D w a) w b = twist D w (a + b) := by
  funext i
  simp [twist, add_mul, add_assoc]

theorem degree_twist (D : V → ℤ) (w : V) (z : ℤ) :
    degree (twist D w z) = degree D + z := by
  rw [twist, degree_add, degree_scale, degree_unit, mul_one]

omit [Fintype V] in
theorem price_twist (m : ℤ) (D : V → ℤ) (w : V) (k : ℤ) :
    price m (twist D w (m*k)) = price m D := by
  funext i
  simp [price, twist, mul_assoc]

theorem quota_twist (hm : 1 ≤ m) (D : V → ℤ) (w : V) (k : ℤ) :
    quota m (twist D w (m*k)) = quota m D + k := by
  have h := degree_twist D w (m*k)
  rw [degree_eq m (twist D w (m*k)), degree_eq m D, price_twist] at h
  apply mul_left_cancel₀ (by omega : m ≠ 0)
  linarith

theorem score_twist (hm : 1 ≤ m) (D : V → ℤ) (w : V) (k t : ℤ) :
    Score m (twist D w (m*k)) t = Score m D t + k*t := by
  rw [Score, Score, quota_twist hm, price_twist]
  ring

/-- The left slope of the shortfall function. -/
def activeCount (c : V → ℤ) (t : ℤ) : ℤ := ∑ i, if c i < t then 1 else 0

omit [DecidableEq V] in
theorem active_bounds (c : V → ℤ) (t : ℤ) :
    0 ≤ activeCount c t ∧ activeCount c t ≤ Fintype.card V := by
  constructor
  · exact sum_nonneg fun _ _ => by split <;> omega
  · have h : (∑ _ : V, (1 : ℤ)) = Fintype.card V := by simp
    rw [← h]
    exact sum_le_sum fun _ _ => by split <;> omega

omit [DecidableEq V] in
theorem shortfall_support (c : V → ℤ) (t s : ℤ) :
    shortfall c t + activeCount c t * (s - t) ≤ shortfall c s := by
  unfold shortfall activeCount
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split <;> simp only [one_mul, zero_mul] <;> omega

omit [DecidableEq V] in
theorem quota_bounds [Nonempty V] (hm : 1 ≤ m) (D : V → ℤ) :
    quota m D - 1 ≤ degree D / m ∧
    degree D / m < quota m D - 1 + Fintype.card V := by
  have hl : (Fintype.card V : ℤ) ≤ degree (price m D) := by
    have h : (∑ _ : V, (1 : ℤ)) = Fintype.card V := by simp
    rw [← h]
    exact sum_le_sum fun i _ => (price_range hm D i).1
  have hu : degree (price m D) ≤ (Fintype.card V : ℤ) * m := by
    have h : (∑ _ : V, m) = (Fintype.card V : ℤ) * m := by simp
    rw [← h]
    exact sum_le_sum fun i _ => (price_range hm D i).2
  have hn : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hp : 0 < m := hm
  rw [Int.le_ediv_iff_mul_le hp, Int.ediv_lt_iff_lt_mul hp, degree_eq m D]
  constructor <;> linarith

/-- A supporting slope produces equality in the conjugate inequality. -/
theorem support_twist (hm : 1 ≤ m) (D : V → ℤ) (w : V) (ht : 0 ≤ t) (htm : t ≤ m)
    (hk : k = activeCount (price m D) t - quota m D) :
    rankValue m (twist D w (m*k)) + 1 = Score m D t + k*t := by
  apply le_antisymm
  · obtain ⟨s,_,_,hs⟩ := rankValue_spec hm (twist D w (m*k))
    rw [← hs, score_twist hm, hk, Score, Score]
    linarith [shortfall_support (price m D) t s]
  · rw [← score_twist hm]
    exact score_le_rankValue _ ht htm

/-- Every threshold is exposed by one of 2n whole-bundle shifts.
The sample interval depends on the degree and not on the price vector. -/
theorem invert_score (hm : 1 ≤ m) (D : V → ℤ) (w : V) (ht : 0 ≤ t) (htm : t ≤ m) :
    ∃ k : ℤ, -1 ≤ k + degree D / m ∧
      k + degree D / m ≤ 2 * (Fintype.card V : ℤ) - 2 ∧
      rankValue m (twist D w (m*k)) + 1 = Score m D t + k*t := by
  have : Nonempty V := ⟨w⟩
  obtain ⟨h₁,h₂⟩ := quota_bounds hm D
  obtain ⟨h₃,h₄⟩ := active_bounds (price m D) t
  refine ⟨activeCount (price m D) t - quota m D, by omega, by omega, ?_⟩
  exact support_twist hm D w ht htm rfl

/-- Ordered samples compare all threshold scores in the same direction. -/
theorem score_le_of_samples (hm : 1 ≤ m) (w : V)
    (hs : ∀ k : ℤ, -1 ≤ k + degree D' / m →
      k + degree D' / m ≤ 2 * (Fintype.card V : ℤ) - 2 →
      rankValue m (twist D w (m*k)) ≤ rankValue m (twist D' w (m*k)))
    (ht : 0 ≤ t) (htm : t ≤ m) : Score m D t ≤ Score m D' t := by
  obtain ⟨k,hl,hu,he⟩ := invert_score hm D' w ht htm
  have h := score_le_rankValue (twist D w (m*k)) ht htm
  rw [score_twist hm] at h
  linarith [hs k hl hu]

/-- Equal degrees give a common finite sample window for both inversions. -/
theorem scores_of_samples (hm : 1 ≤ m) (w : V) (hd : degree D = degree D')
    (hs : ∀ k : ℤ, -1 ≤ k + degree D / m →
      k + degree D / m ≤ 2 * (Fintype.card V : ℤ) - 2 →
      rankValue m (twist D w (m*k)) = rankValue m (twist D' w (m*k)))
    (ht : 0 ≤ t) (htm : t ≤ m) : Score m D t = Score m D' t := by
  apply le_antisymm
  · apply score_le_of_samples hm w _ ht htm
    rw [← hd]
    exact fun k hl hu => (hs k hl hu).le
  · exact score_le_of_samples hm w (fun k hl hu => (hs k hl hu).ge) ht htm

end Bundle
