import Head

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


/-- Greedy digit and remainder. The digit after zero remainder is always zero. -/
def digit (x : ℝ) := decide (τ ≤ x)
def shift (x : ℝ) := if x < τ then φ*x else φ*x-1
def Ends (x : ℝ) := ∃ i : ℕ, (shift^[i]) x = 0

theorem shift_low (h : x<τ) : shift x = φ*x := by unfold shift;rw [ite_eq_left h]
theorem shift_high (h : τ≤x) : shift x = φ*x-1 := by unfold shift;rw [ite_eq_right h.not_gt]
theorem shift_forced (h : τ≤x) (hu : x<1) : shift x < τ := by
  rw [shift_high h];nlinarith [sum_id,goldenRatio_pos]

theorem shift_bounds (hx : 0≤x) (hu : x<1) : 0≤shift x ∧ shift x<1 := by
  rcases lt_or_ge x τ with h|h
  · rw [shift_low h]
    exact ⟨mul_nonneg goldenRatio_pos.le hx,by nlinarith [goldenRatio_pos,phi_tau]⟩
  exact ⟨by rw [shift_high h];nlinarith [goldenRatio_pos,phi_tau],
    (shift_forced h hu).trans tau_lt⟩

theorem Ends.back (h : Ends (shift x)) : Ends x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1,by rw [Function.iterate_succ_apply,hi]⟩

theorem Ends.twin (h : Ends x) : ∃ y, Twin x y := by
  obtain ⟨i,hi⟩ := h
  induction i generalizing x with
  | zero => rw [Function.iterate_zero_apply] at hi;rw [hi];exact ⟨0,Twin.zero⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hi
    obtain ⟨y,hy⟩ := ih hi
    rcases lt_or_ge x τ with h|h
    · have he : τ*shift x=x := by rw [shift_low h,← mul_assoc,tau_phi,one_mul]
      exact ⟨_,he ▸ (Twin.tau.mul hy)⟩
    have he : τ*(shift x+1)=x := by rw [shift_high h,sub_add_cancel,← mul_assoc,tau_phi,one_mul]
    exact ⟨_,he ▸ (Twin.tau.mul (hy.add Twin.one))⟩

theorem ends_desc (h : Twin x y) (hx : 0≤x) (hu : x<1)
    (m : ℕ) (hm : 3*|y|≤m) : Ends x := by
  induction m generalizing x y with
  | zero =>
    have he : y=0 := abs_eq_zero.mp (by norm_num at hm;linarith [abs_nonneg y])
    exact ⟨0,h.symm.eq_zero he⟩
  | succ m ih =>
    rcases hx.eq_or_lt with rfl|hx
    · exact ⟨0,rfl⟩
    have hy : φ≤|y| := by
      rcases h.dichotomy hx hu with h|h
      · linarith [le_abs_self y,goldenRatio_sq]
      linarith [neg_le_abs y]
    push_cast at hm
    obtain ⟨h1,h2⟩ := shift_bounds hx.le hu
    have ht : 1≤τ*|y| := by nlinarith [tau_pos,tau_phi]
    apply Ends.back
    rcases lt_or_ge x τ with hh|hh
    · apply ih (show Twin (shift x) (ψ*y) by rw [shift_low hh];exact Twin.phi.mul h) h1 h2
      rw [abs_mul,abs_of_neg goldenConj_neg]
      nlinarith [tau_hi,one_lt_goldenRatio]
    apply Ends.back
    obtain ⟨h3,h4⟩ := shift_bounds h1 h2
    apply ih (show Twin (shift (shift x)) (ψ*(ψ*y-1)) by
      rw [shift_low (shift_forced hh hu),shift_high hh]
      exact Twin.phi.mul ((Twin.phi.mul h).sub Twin.one)) h3 h4
    have ha := abs_sub_le (ψ*y) 0 1
    rw [sub_zero,zero_sub,abs_neg,abs_one,abs_mul,abs_of_neg goldenConj_neg] at ha
    rw [abs_mul,abs_of_neg goldenConj_neg]
    have he : τ*(τ*|y|+1) = |y| - τ*|y|+τ := by linear_combination (|y|) * tau_sq
    linarith [mul_le_mul_of_nonneg_left ha tau_pos.le,tau_hi]

theorem twin_ends (h : Twin x y) (hx : 0≤x) (hu : x<1) : Ends x := by
  obtain ⟨m,hm⟩ := exists_nat_ge (3*|y|)
  exact ends_desc h hx hu m hm

/-- Full finite expansion. The last implication forbids 11 across the point. -/
def Expansion (N : ℤ) (x : ℝ) := ∃ X Y, Head X Y ∧ (N:ℝ)=X+x ∧ 0≤x ∧ x<1 ∧
  Ends x ∧ (τ≤x → Head0 X Y)


end Phi
