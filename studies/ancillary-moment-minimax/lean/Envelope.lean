import Comparison
import Mathlib.Analysis.Real.Sqrt

/-! An exact feasibility test for a single horizon, valid for unrestricted decision rules. -/

noncomputable section
namespace Ancillary

def Feasible (n : ℕ) (P Q : ℝ) : Prop :=
  0 ≤ P ∧ 0 ≤ Q ∧ ∀ a : ℝ, 0 < a → a/(n+a) ≤ a*P+Q

theorem below_feasible {n : ℕ} {f : ℕ → ℝ} {P Q : ℝ} (h : Below n f P Q) :
    Feasible n P Q := by
  refine ⟨?_,?_,fun _ ha => dual_bound ha h⟩
  · simpa [cap] using (risk_nonneg n f (x := 0) (by norm_num) (by norm_num)).trans
      (h _ (by norm_num) (by norm_num))
  · simpa [cap] using (risk_nonneg n f (x := 1) (by norm_num) le_rfl).trans
      (h _ (by norm_num) le_rfl)

theorem bias_bound {n : ℕ} {P b : ℝ} (hn : 0 < n) (hp : 0 ≤ P) (hb : 0 ≤ b) (hu : b < 1)
    (h : ∀ a : ℝ, 0 < a → a/(n+a) ≤ a*P+b^2) : (1-b)^2 ≤ n*P := by
  have q : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have r : 0 < 1-b := by linarith
  rcases hb.eq_or_lt with e|e
  · subst b
    by_contra! f
    let z : ℝ := (1-n*P)/(P+1)
    have p : 0 < P+1 := by linarith
    have a : 0 < z := div_pos (by linarith) p
    have w := (div_le_iff₀ (add_pos q a)).mp (h z a)
    have v : z*(P+1) = 1-n*P := div_mul_cancel₀ _ p.ne'
    have g : 1 ≤ P*((n : ℝ)+z) := by
      apply le_of_mul_le_mul_left _ a
      linarith
    linarith
  · let z : ℝ := n*b/(1-b)
    have a : 0 < z := div_pos (mul_pos q e) r
    have w := h z a
    have v : z*(1-b) = n*b := div_mul_cancel₀ _ r.ne'
    have g : z/(n+z) = b := (div_eq_iff (add_pos q a).ne').mpr (by linarith)
    rw [g] at w
    apply le_of_mul_le_mul_left _ e
    linear_combination (1-b)*w + P*v

theorem line_exists {n : ℕ} {P Q : ℝ} (hn : 0 < n) (h : Feasible n P Q) :
    ∃ u : ℝ, n*u^2 ≤ P ∧ (1-n*u)^2 ≤ Q := by
  obtain ⟨hp,hq,f⟩ := h
  let b := Real.sqrt Q
  have p : 0 ≤ b := Real.sqrt_nonneg _
  have e : b^2 = Q := Real.sq_sqrt hq
  rcases le_or_gt 1 b with a|a
  · exact ⟨0,by simpa,by nlinarith⟩
  have r : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← e] at f
  have m := bias_bound hn hp p a f
  refine ⟨(1-b)/n, ?_, ?_⟩
  · field_simp
    linarith
  · rw [mul_div_cancel₀ _ r.ne', sub_sub_cancel, e]

theorem feasible_iff {n : ℕ} (hn : 0 < n) (P Q : ℝ) :
    Feasible n P Q ↔ ∃ f, Below n f P Q := by
  constructor
  · intro h
    obtain ⟨u,a,b⟩ := line_exists hn h
    exact ⟨_,below_line a b⟩
  · rintro ⟨f,h⟩
    exact below_feasible h

theorem sqrt_iff {n : ℕ} (hn : 0 < n) (P Q : ℝ) :
    Feasible n P Q ↔ 0 ≤ P ∧ 0 ≤ Q ∧ 1 ≤ Real.sqrt (n*P) + Real.sqrt Q := by
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro h
    obtain ⟨u,a,b⟩ := line_exists hn h
    have c : n*u ≤ Real.sqrt (n*P) := Real.le_sqrt_of_sq_le
      (by nlinarith [mul_le_mul_of_nonneg_left a p.le])
    have d := Real.le_sqrt_of_sq_le b
    exact ⟨h.1,h.2.1,by linarith⟩
  · rintro ⟨a,b,e⟩
    let t := Real.sqrt Q
    have f : t^2 = Q := Real.sq_sqrt b
    rcases le_or_gt 1 t with h|h
    · exact below_feasible (below_line (u := 0) (by simpa) (by nlinarith))
    have u : 1-t ≤ Real.sqrt (n*P) := by unfold t; linarith
    have v : (1-t)^2 ≤ n*P := by
      nlinarith [Real.sq_sqrt (mul_nonneg p.le a),Real.sqrt_nonneg (n*P)]
    apply below_feasible (below_line (u := (1-t)/n) _ _)
    · field_simp
      linarith
    · rw [mul_div_cancel₀ _ p.ne', sub_sub_cancel, f]

end Ancillary
