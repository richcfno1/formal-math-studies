import WeightedSix

/-! The real-capacity phase transition lies strictly above the binary one. -/

namespace OddCut

noncomputable section
open scoped Classical

def At (d r : ℝ) (n : ℕ) : Prop :=
  ∃ (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ), Fixed w A d r

def atomicSize (d r : ℝ) : ℕ := if fits d r then 5 else 6

def critical (d : ℝ) : ℝ := Real.sqrt (d^2+d/2)-d

variable {d r : ℝ}

theorem capacity_minimum (ht : 3 < 8*d) (hr : Region d r) :
    At d r (atomicSize d r) ∧ ∀ n, At d r n → atomicSize d r ≤ n := by
  unfold atomicSize
  by_cases hf : fits d r
  · rw [ite_eq_left hf]
    refine ⟨weighted_five ht hr hf,?_⟩
    rintro n ⟨w,A,h⟩
    simpa using at_least_five h.1 ht
  rw [ite_eq_right hf]
  have h₅ (n) (h : At d r n) : 6 ≤ n := by
    obtain ⟨w,A,h⟩ := h
    have hn : 5 ≤ n := by simpa using at_least_five h.1 ht
    by_contra! hs
    exact hf (five_necessary h ht (by rw [Fintype.card_fin]; omega))
  have hp : 0 < low d := by unfold low; linarith
  have hl : low d ^ 2 < r := by
    refine lt_of_le_of_ne hr.2.1 ?_
    intro he
    obtain ⟨hd,hb,hx⟩ := bottom_example hp hr.1
    have := h₅ 5 ⟨_,_,hd,hb.trans he,0,hx⟩
    omega
  have hu : r < 1/25 := by
    apply hr.2.2.1.lt_of_ne
    intro he
    rw [hr.2.2.2 he,he] at hl
    norm_num [low] at hl
  have hpos := (sq_pos_of_pos hp).trans hl
  have hq := Real.sqrt_pos_of_pos hpos
  have hs := Real.sq_sqrt hpos.le
  obtain ⟨w,A,h⟩ := weighted_six (by linarith : 0 < d)
    (by nlinarith : low d < Real.sqrt r) hq (by nlinarith)
  rw [hs] at h
  exact ⟨⟨w,A,h⟩,h₅⟩

theorem critical_equation (hd : 0 < d) :
    0 < critical d ∧ 2*critical d ^ 2 + 4*d*critical d = d := by
  have he := Real.sq_sqrt (show 0 ≤ d^2+d/2 by nlinarith)
  have hp := Real.sqrt_nonneg (d^2+d/2)
  unfold critical
  exact ⟨by nlinarith,by nlinarith⟩

theorem fits_iff (hd : 0 < d) (hr : 0 ≤ r) :
    fits d r ↔ r ≤ critical d ^ 2 := by
  obtain ⟨hp,he⟩ := critical_equation hd
  have hq := Real.sqrt_nonneg r
  have hs := Real.sq_sqrt hr
  unfold fits
  constructor
  · intro h
    by_contra! hc
    have hz : critical d < Real.sqrt r := by nlinarith
    linarith [mul_lt_mul_of_pos_left hz hd]
  · intro h
    have hz : Real.sqrt r ≤ critical d := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hz hd.le]

/-- All three size regimes have nonempty interior as long as d < 2/5. -/
theorem distinct_thresholds (ht : 3 < 8*d) (hu : 5*d < 2) :
    low d ^ 2 < cap d ∧ cap d < critical d ^ 2 ∧ critical d ^ 2 < 1/25 := by
  have hd : 0 < d := by linarith
  obtain ⟨hp,he⟩ := critical_equation hd
  have hg := sub_pos.mpr hu
  have ht' : critical d < 1/5 := by
    by_contra! hl
    nlinarith [mul_le_mul_of_nonneg_left hl hd.le]
  refine ⟨?_,?_,by nlinarith⟩
  · unfold low cap
    nlinarith [mul_pos hg (show 0 < 11*d-3 by linarith)]
  have ident : (d-2*cap d)^2 - 16*d^2*cap d = d^2*(2-5*d)^2/9 := by
    unfold cap
    ring
  have hne : 0 < d^2*(2-5*d)^2/9 :=
    div_pos (mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos hg)) (by norm_num)
  by_contra! hc
  have h1 : d-2*cap d ≤ 4*d*critical d := by linarith
  have h2 : 0 ≤ d-2*cap d := by unfold cap; nlinarith
  have h3 := mul_self_le_mul_self h2 h1
  nlinarith only [hne,ident,h3,mul_le_mul_of_nonneg_left hc (sq_nonneg d)]

end
end OddCut
