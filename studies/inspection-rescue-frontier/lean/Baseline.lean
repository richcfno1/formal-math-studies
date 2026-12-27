import Floor

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {p : ℝ}

def single (V : Type) [Fintype V] (p : ℝ) : ℝ := (1 - u V p) / m V
def double (V : Type) [Fintype V] (p : ℝ) : ℝ := u V p / (m V * (m V - 1))
def step (V : Type) [Fintype V] (p : ℝ) : ℝ := min (single V p / 2) (double V p)

omit [LinearOrder V] in
theorem weights (hp : Interior V p) :
    0 < single V p ∧ 0 < double V p ∧ 0 < step V p ∧
    single V p * m V = 1 - u V p ∧ double V p * (m V * (m V - 1)) = u V p ∧
    single V p + double V p * (2 * (m V - 1)) = p := by
  have hm : 0 < m V := by linarith [hp.large]
  have h1 : 0 < m V - 1 := by linarith [hp.large]
  have a : 0 < single V p := div_pos (by linarith [hp.hi]) hm
  have b : 0 < double V p := div_pos hp.lo (mul_pos hm h1)
  refine ⟨a, b, lt_min (by linarith) b, div_mul_cancel₀ _ hm.ne',
    div_mul_cancel₀ _ (mul_pos hm h1).ne', ?_⟩
  unfold single double u
  field_simp
  ring

def base (i : V) (p : ℝ) : Law (Finset V) :=
  single V p • (∑ j, off i j • atom {j}) +
  double V p • (∑ j, ∑ k, tri i j k • atom {j,k})

theorem base_apply (i : V) (p : ℝ) (f : Finset V → ℝ) :
    base i p f = single V p * (∑ j, off i j * f {j}) +
      double V p * (∑ j, ∑ k, tri i j k * f {j,k}) := by
  simp [base, LinearMap.sum_apply, atom]

theorem singles_hit (i l : V) : ∑ j, off i j * hit l {j} = off i l := by
  simp [hit]

theorem doubles_hit (i l : V) :
    ∑ j, ∑ k, tri i j k * hit l {j,k} = 2 * (m V - 1) * off i l := by
  have e (j k : V) : tri i j k * hit l {j,k} =
      (if l = j then tri i j k else 0) + (if l = k then tri i k j else 0) := by
    rw [tri_swap i k j]
    by_cases a : l = j <;> by_cases b : l = k
    · subst j; subst k; simp [tri, off]
    all_goals simp [hit, a, b]
    all_goals grind
  simp only [e, sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => if l = j then tri i j k else 0)]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, tri_sum]
  ring

theorem base_attack (hp : Interior V p) (i : V) : Attack i p (base i p) := by
  obtain ⟨ha,hb,_,ea,eb,z⟩ := weights hp
  refine ⟨⟨?_, fun f hf => ?_⟩, fun l hl => ?_⟩
  · rw [base_apply]
    simp only [mul_one, off_sum, total_tri, ea, eb]
    ring
  · rw [base_apply]
    have x (j k : V) : 0 ≤ off j k := by unfold off; split <;> norm_num
    exact add_nonneg
      (mul_nonneg ha.le (sum_nonneg fun j _ => mul_nonneg (x i j) (hf _)))
      (mul_nonneg hb.le (sum_nonneg fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (x i j) (x i k)) (x j k)) (hf _)))
  · rw [base_apply, singles_hit, doubles_hit, show off i l = 1 by simp [off, hl.symm],
      mul_one, mul_one, z]

theorem base_pay {s : Search V} (hs : Prob s) (hp : Interior V p) (i : V) :
    payoff s i (base i p) = 1 - p * rank s i + double V p * row s i := by
  rw [payoff_formula hs (base_attack hp i), base_apply]
  have e (j k : V) : tri i j k * s (last i j k) = s (last i j k) := by
    by_cases h : Valid i j k
    · simp [tri_eq i j k h]
    simp [(zero_case s i j k h).2]
  simp [row, singleton_rebate, pair_rebate, e]

theorem base_sum {s : Search V} (hs : Prob s) (hp : Interior V p) :
    ∑ i, payoff s i (base i p) = (Fintype.card V : ℝ) * value V p := by
  have hb := (weights hp).2.2.2.2.1
  simp only [base_pay hs hp, sum_add_distrib, sum_sub_distrib, ← mul_sum, rank_sum hs,
    row_sum hs, sum_const, card_univ, nsmul_eq_mul]
  unfold value u at *
  nlinarith [congrArg (fun t => (Fintype.card V : ℝ) * t) hb]

end Rescue
