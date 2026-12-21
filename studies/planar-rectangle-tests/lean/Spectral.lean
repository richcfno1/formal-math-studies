import Price

/-!
# From two pricing rules to a universal separation

The model has a real-valued score on lists of rectangles. The hypotheses
record its value on a single rectangle and its direct sum rule. The
existence of compatible spectral functionals on all tensors is external
to this model.
-/

namespace RectTest
noncomputable section

def normalized (a b c h : ℝ) : ℝ := (2 : ℝ) ^ (h / ((a+b+c)/2))

/-- Only nonempty lists are assigned a logarithmic value by the rules. -/
def WireRules (a b c : ℝ) (H : List (ℕ × ℕ) → ℝ) : Prop :=
  (∀ i j : ℕ, H [(i,j)] = i*a + j*b) ∧
  ∀ L M : List (ℕ × ℕ), L ≠ [] → M ≠ [] →
    normalized a b c (H (L ++ M)) = normalized a b c (H L) + normalized a b c (H M)

theorem normalized_mono (a b c : ℝ) (ht : 0 < a+b+c) :
    StrictMono (normalized a b c) := by
  intro x y h
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right h (by linarith))

theorem rectangle_value (a b c : ℝ) (i j : ℕ) :
    normalized a b c (i*a + j*b) = price [(i,j)] a b c := by
  let d := (a+b+c)/2
  have he : ((i:ℝ)*a + j*b)/d = a/d*i + b/d*j := by ring
  change (2 : ℝ) ^ (((i:ℝ)*a + j*b)/d) = value [(i,j)] ((2 : ℝ)^(a/d)) ((2 : ℝ)^(b/d))
  rw [he, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_mul_natCast (by norm_num),
    Real.rpow_mul_natCast (by norm_num)]
  simp [value]

theorem price_append (L M : List (ℕ × ℕ)) (a b c : ℝ) :
    price (L ++ M) a b c = price L a b c + price M a b c := by
  simp [price, value]

theorem evaluation {a b c : ℝ} {H : List (ℕ × ℕ) → ℝ} (h : WireRules a b c H)
    (L : List (ℕ × ℕ)) (hl : L ≠ []) : normalized a b c (H L) = price L a b c := by
  induction L with
  | nil => exact (hl rfl).elim
  | cons z L ih =>
    obtain ⟨i,j⟩ := z
    by_cases hL : L = []
    · subst L
      rw [h.1, rectangle_value]
    · change normalized a b c (H ([(i,j)] ++ L)) = price ([(i,j)] ++ L) a b c
      rw [h.2 _ _ (by simp) hL, h.1, rectangle_value, ih hL, price_append]

theorem price_pos (L : List (ℕ × ℕ)) (hl : L ≠ []) (a b c : ℝ) : 0 < price L a b c := by
  induction L with
  | nil => exact (hl rfl).elim
  | cons z L ih =>
    obtain ⟨i,j⟩ := z
    have h : 0 < price [(i,j)] a b c := by
      rw [← rectangle_value, normalized]
      positivity
    by_cases hL : L = []
    · subst L
      exact h
    · change 0 < price ([(i,j)] ++ L) a b c
      rw [price_append]
      exact add_pos h (ih hL)

/-- The rules are consistent for each triple of positive total length. -/
theorem rules_exist (a b c : ℝ) (ht : 0 < a+b+c) :
    ∃ H, WireRules a b c H := by
  let d := (a+b+c)/2
  let H (L : List (ℕ × ℕ)) := d * (Real.log (price L a b c) / Real.log 2)
  have hd : d ≠ 0 := by dsimp [d]; linarith
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have he (L : List (ℕ × ℕ)) (hl : L ≠ []) : normalized a b c (H L) = price L a b c := by
    change (2:ℝ) ^ ((d * (Real.log (price L a b c) / Real.log 2)) / d) = _
    rw [mul_div_cancel_left₀ _ hd, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      mul_div_cancel₀ _ h2, Real.exp_log (price_pos L hl a b c)]
  refine ⟨H, ?_, ?_⟩
  · intro i j
    apply (normalized_mono a b c ht).injective
    rw [he _ (by simp), rectangle_value]
  · intro L M hl hm
    rw [he _ (by simp [hl]), he _ hl, he _ hm, price_append]

/-- A single identity controls both the collinear and strict cases. -/
theorem spectral_difference {a b c : ℝ} {H : List (ℕ × ℕ) → ℝ} (h : WireRules a b c H) :
    normalized a b c (H X) - normalized a b c (H Y) =
      factor (normalized a b c a) (normalized a b c b) := by
  rw [evaluation h X (by decide), evaluation h Y (by decide)]
  exact difference _ _

theorem spectral_line {a b c : ℝ} {H : List (ℕ × ℕ) → ℝ} (h : WireRules a b c H)
    (ht : 0 < a+b+c) (hl : a = b+c ∨ b = a+c ∨ c = a+b) : H X = H Y := by
  apply (normalized_mono a b c ht).injective
  rw [evaluation h X (by decide), evaluation h Y (by decide)]
  exact line a b c ht hl

theorem spectral_interior {a b c : ℝ} {H : List (ℕ × ℕ) → ℝ} (h : WireRules a b c H)
    (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) : H Y < H X := by
  apply (normalized_mono a b c (by linarith)).lt_iff_lt.mp
  rw [evaluation h X (by decide), evaluation h Y (by decide)]
  exact interior a b c ha hb hc

end
end RectTest
