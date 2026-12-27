import Optimality

/-! The maximizing path is also the worst case for inverse amplification. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

def minSurvival (a r m x : ℝ) (n : ℕ) :=
  (x-a*m) * baseCost a r ^ n / ((1-a) * (r^n*m))

theorem complete_min (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) (hx : a*m < x) (ht : 0 < t)
    {p} (len : List.length p = t) (v : Plan (r^t*m) m p) :
    minSurvival a r m x t ≤ survive (floorRate a) m x p ∧
      (survive (floorRate a) m x p = minSurvival a r m x t ↔ p = geometric r m t) := by
  subst t
  have ne : p ≠ [] := List.ne_nil_of_length_pos ht
  have w := survive_pos (rate_floor ha _) s hx v
  have d := mul_pos (sub_pos.mpr ha) (s.1.trans_le s.2.1)
  have u := completion_product ha s.1 x v ne
  obtain ⟨l, eq⟩ := least_cost a0 ha hr s.1 s.2.1 v le_rfl
  have h := sub_pos.mpr hx
  have e : (x-a*m) * cost a m p ≤ survive (floorRate a) m x p *
      ((1-a) * (r^p.length*m)) := by
    rw [← u]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (peak_range s.2.1 v).2 (sub_nonneg.mpr ha.le)) w.le
  unfold minSurvival
  refine ⟨(div_le_iff₀ d).mpr ((mul_le_mul_of_nonneg_left l h.le).trans e), ?_, ?_⟩
  · intro j
    rw [(eq_div_iff d.ne').mp j] at e
    exact eq (le_antisymm (le_of_mul_le_mul_left e h) l)
  intro j
  rw [eq_div_iff d.ne']
  have c := geometric_cost s.1 hr a p.length
  have b := geometric_peak r m p.length
  rw [← j] at b c
  rw [← b, u, c]

theorem coefficient_pos (ha : a < 1) (hr : 1 ≤ r) (hm : 0 < m)
    (hx : a*m < x) (n : ℕ) : 0 < minSurvival a r m x n :=
  div_pos (mul_pos (sub_pos.mpr hx) (pow_pos (base_pos ha hr) _))
    (mul_pos (sub_pos.mpr ha) (mul_pos (pow_pos (zero_lt_one.trans_le hr) _) hm))

theorem control (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) (hx : a*m < x) (ht : 0 < t)
    {p} (len : List.length p = t) (v : Plan (r^t*m) m p)
    {g : Payoff} (hg : ∀ u, u.length = t → |g u| ≤ 1) :
    |inverse (floorRate a) m x g p| ≤ 2 / minSurvival a r m x t - 1 := by
  have e := (complete_min a0 ha hr s hx ht len v).1
  refine (inverse_bound (rate_floor ha _) s hx v (fun u hu => hg u (hu.trans len))).trans ?_
  exact sub_le_sub (div_le_div_of_nonneg_left (by norm_num)
    (coefficient_pos ha hr s.1 hx _) e) le_rfl

theorem control_sharp (a0 : 0 < a) (ha : a < 1) (hr : 1 < r)
    (s : State (floorRate a) (r^t * m) m x) (hx : a*m < x) (ht : 0 < t) :
    ∃ g : Payoff, (∀ u, |g u| ≤ 1) ∧ inverse (floorRate a) m x g (geometric r m t) =
      2 / minSurvival a r m x t - 1 := by
  have v := geometric_plan hr.le s.1 t
  have e := (complete_min a0 ha hr.le s hx ht (geometric_length r m t) v).2.mpr rfl
  refine ⟨fun u => if u = geometric r m t then 1 else -1, ?_, ?_⟩
  · intro u
    by_cases hu : u = geometric r m t <;> simp [hu]
  rw [inverse_sharp (rate_floor ha _) s hx v (geometric_rising hr s.1 t), e]

end RecordLaw
