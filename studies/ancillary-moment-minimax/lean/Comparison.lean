import Score

/-! Relate pointwise quadratic risk envelopes to one-parameter supporting lines. -/

noncomputable section
namespace Ancillary

theorem tilt {f : ℝ → ℝ} (df : Differentiable ℝ f) (a b x : ℝ) :
    op a (fun y => f y + b*y) x = op a f x + b*(1-(1+a)*x^2) := by
  have h := ((df x).hasDerivAt.add ((hasDerivAt_id' x).const_mul b)).deriv
  simp only [Pi.add_def] at h
  rw [op, h, op]
  ring

theorem compare_caps {A B P Q a : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a) (df : Differentiable ℝ f)
    (hg : ∀ x, -1 ≤ x → x ≤ 1 → 0 ≤ g x)
    (h : ∀ x, -1 ≤ x → x ≤ 1 → cap A B x + g x + op a f x ≤ cap P Q x) :
    a*A+B ≤ a*P+Q ∧ (a*A+B = a*P+Q → ∃ x, -1 < x ∧ x < 1 ∧ g x = 0) := by
  rcases lt_or_ge (a*A+B) (a*P+Q) with t|t
  · exact ⟨t.le,fun e => (t.ne e).elim⟩
  let b := (A-P-B+Q)/(1+a)
  let F := fun y => f y + b*y
  have d : Differentiable ℝ F := df.add (differentiable_const _ |>.mul differentiable_id)
  have p : 0 < 1+a := by linarith
  have e (x : ℝ) : cap A B x + g x + op a f x - cap P Q x =
      (a*A+B-(a*P+Q))/(1+a) + g x + op a F x := by
    unfold F b
    rw [tilt df]
    unfold cap
    field_simp
    ring
  have u : 0 ≤ (a*A+B-(a*P+Q))/(1+a) := div_nonneg (sub_nonneg.mpr t) p.le
  have q (x : ℝ) (l : -1 ≤ x) (r : x ≤ 1) : op a F x ≤ 0 := by
    linarith [h x l r, hg x l r, e x]
  obtain ⟨x,l,r,w⟩ := principle ha d q
  have b' : (a*A+B-(a*P+Q))/(1+a) ≤ 0 := by
    linarith [h x l.le r.le, hg x l.le r.le, e x]
  refine ⟨?_, fun _ => ⟨x,l,r,le_antisymm ?_ (hg x l.le r.le)⟩⟩
  · have z := (div_le_iff₀ p).mp b'
    linarith
  · linarith [h x l.le r.le,e x]

def Below (n : ℕ) (f : ℕ → ℝ) (P Q : ℝ) : Prop :=
  ∀ x, -1 ≤ x → x ≤ 1 → risk n f x ≤ cap P Q x

theorem dual_bound {n : ℕ} {f : ℕ → ℝ} {P Q a : ℝ} (ha : 0 < a) (h : Below n f P Q) :
    a/(n+a) ≤ a*P+Q := by
  rw [← shrink_support n ha]
  refine (compare_caps ha (bias_diff n a f) (fun _ => penalty_nonneg n a f) ?_).1
  intro x l u
  rw [← risk_split _ ha]
  exact h x l u

theorem below_line {n : ℕ} {P Q u : ℝ} (a : n*u^2 ≤ P) (b : (1-n*u)^2 ≤ Q) :
    Below n (line n u) P Q := by
  intro x l r
  have p : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  rw [risk_line,cap,cap]
  exact add_le_add (mul_le_mul_of_nonneg_right a p) (mul_le_mul_of_nonneg_right b (sq_nonneg _))

end Ancillary
