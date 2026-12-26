import Arc

/-!
# The extremal periodic signal

Each edge carries its own continuous function. Its endpoint is identified
with the next origin. Only restrictions to the closed edges enter the model.
-/
open Finset intervalIntegral
noncomputable section
namespace Robust

variable {n : ℕ} [NeZero n]
abbrev Signal (n : ℕ) := ZMod n → ℝ → ℝ

def Model (g : ZMod n → ℝ) (f : Signal n) : Prop :=
  (∀ i, Continuous (f i)) ∧
  (∀ i, f i (g i) = f (i+1) 0) ∧
  ∀ i, ∀ x ∈ Set.Icc 0 (g i), ∀ y ∈ Set.Icc 0 (g i), f i x - f i y ≤ |x-y|

def area (g : ZMod n → ℝ) (f : Signal n) : ℝ :=
  ∑ i, ∫ x in (0 : ℝ)..g i, f i x

def roof (g : ZMod n → ℝ) (D : Finset (ZMod n)) (i : ZMod n) : ℝ → ℝ :=
  tent (past g D i) (future g D (i+1)) (g i)

variable {D : Finset (ZMod n)} {g : ZMod n → ℝ} {i : ZMod n} {f : Signal n}

theorem roof_start (hg : Mesh g) (hD : D ≠ univ) (i : ZMod n) :
    roof g D i 0 = min (past g D i) (future g D i) := by
  simp only [roof, tent, add_zero, sub_zero]
  by_cases hi : i ∈ D
  · rw [future_step g hD hi]
  rw [past_zero g hi, future_zero g hi, min_eq_left (add_nonneg (future_nonneg hg _ _) (hg.1 _)),
    min_self]

theorem roof_end (hg : Mesh g) (hD : D ≠ univ) (i : ZMod n) :
    roof g D i (g i) = min (past g D (i+1)) (future g D (i+1)) := by
  simp only [roof, tent, add_sub_cancel_right]
  by_cases hi : i+1 ∈ D
  · rw [past_step g hD hi]
  rw [past_zero g hi, future_zero g hi, min_eq_right (add_nonneg (past_nonneg hg _ _) (hg.1 _)),
    min_self]

theorem roof_model (hg : Mesh g) (hD : D ≠ univ) : Model g (roof g D) :=
  ⟨fun _ => tent_cont _ _ _, fun i => (roof_end hg hD i).trans (roof_start hg hD _).symm,
    fun _ _ _ _ _ => tent_lip _ _ _ _ _⟩

theorem roof_zero (hg : Mesh g) (hD : D ≠ univ) (hi : i ∉ D) : roof g D i 0 = 0 := by
  rw [roof_start hg hD, past_zero g hi, future_zero g hi, min_self]

theorem edge_area (hg : Mesh g) (hD : D ≠ univ) (i : ZMod n) :
    4 * (∫ x in (0 : ℝ)..g i, roof g D i x) =
      (g i ^ 2 + 2 * g i * past g D i) +
        potential (past g D (i+1)) (future g D (i+1)) -
        potential (past g D i) (future g D i) := by
  have h₁ : potential (past g D i + g i) (future g D (i+1)) =
      potential (past g D (i+1)) (future g D (i+1)) := by
    by_cases hi : i+1 ∈ D
    · rw [past_step g hD hi]
    rw [past_zero g hi, future_zero g hi]
    simp [potential, max_eq_left (add_nonneg (past_nonneg hg D i) (hg.1 i))]
  have h₂ : potential (past g D i) (future g D (i+1) + g i) =
      potential (past g D i) (future g D i) := by
    by_cases hi : i ∈ D
    · rw [future_step g hD hi]
    rw [past_zero g hi, future_zero g hi]
    simp [potential]
    linarith only [hg.1 i, future_nonneg hg D (i+1)]
  unfold roof
  rw [tent_eval _ _ _ (hg.1 i), h₁, h₂]

theorem roof_area (hg : Mesh g) (hD : D ≠ univ) : 4 * area g (roof g D) = loss g D := by
  have h := sum_shift (fun i => potential (past g D i) (future g D i)) 1
  unfold area loss
  rw [mul_sum]
  simp only [edge_area hg hD, sum_sub_distrib, sum_add_distrib, h, add_sub_cancel_right]

def raise (f : Signal n) (c : ℝ) : Signal n := fun i x => f i x + c

omit [NeZero n] in
theorem model_raise (hf : Model g f) (c : ℝ) : Model g (raise f c) := by
  refine ⟨fun i => (hf.1 i).add continuous_const, fun i => by simp [raise, hf.2.1 i], ?_⟩
  intro i x hx y hy
  simpa [raise] using hf.2.2 i x hx y hy

theorem area_raise (hg : Mesh g) (hf : Model g f) (c : ℝ) :
    area g (raise f c) = area g f + c := by
  unfold area raise
  simp only [integral_add ((hf.1 _).intervalIntegrable _ _) intervalIntegrable_const,
    integral_const, sub_zero, smul_eq_mul, sum_add_distrib, ← sum_mul, hg.2, one_mul]

omit [NeZero n] in
theorem model_neg (hf : Model g f) : Model g (-f) := by
  refine ⟨fun i => (hf.1 i).neg, fun i => by simp [hf.2.1 i], ?_⟩
  intro i x hx y hy
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm y x] using hf.2.2 i y hy x hx

theorem area_neg (g : ZMod n → ℝ) (f : Signal n) : area g (-f) = -area g f := by
  simp [area, integral_neg]

end Robust
