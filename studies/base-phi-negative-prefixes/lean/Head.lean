import Lattice

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


/-- The finite nonnegative powers of a base-φ word. Constructors prepend
    0 or 10 to its list read from the radix point outward. -/
inductive Head : ℝ → ℝ → Prop
  | empty : Head 0 0
  | low {x y : ℝ} : Head x y → Head (φ*x) (ψ*y)
  | high {x y : ℝ} : Head x y → Head (1+φ^2*x) (1+ψ^2*y)

def Head0 (x y : ℝ) := ∃ u v, Head u v ∧ x=φ*u ∧ y=ψ*v

theorem Head.bounds (h : Head x y) : Twin x y ∧ 0≤x ∧ -1<y ∧ y<φ := by
  induction h with
  | empty => exact ⟨Twin.zero,le_rfl,by norm_num,goldenRatio_pos⟩
  | @low x y _ ih =>
    obtain ⟨ht,hx,hl,hu⟩ := ih
    exact ⟨Twin.phi.mul ht,mul_nonneg goldenRatio_pos.le hx,
      by nlinarith [goldenConj_neg,goldenConj_mul_goldenRatio],
      by nlinarith [goldenConj_neg,sum_id]⟩
  | @high x y _ ih =>
    obtain ⟨ht,hx,hl,hu⟩ := ih
    have h1 : ψ^2*φ = τ := by linear_combination ψ * goldenConj_mul_goldenRatio
    have hp : 0<ψ^2 := sq_pos_of_neg goldenConj_neg
    exact ⟨Twin.one.add ((Twin.phi.pow 2).mul ht),by positivity,
      by nlinarith [goldenConj_sq,goldenConj_neg,mul_lt_mul_of_pos_left hl hp],
      by linarith [sum_id,mul_lt_mul_of_pos_left hu hp]⟩

theorem one_le_of_bounds (h : Twin x y) (h0 : 0<x) (hl : -1<y) (hu : y<φ) : 1≤x := by
  by_contra! hh
  rcases h.dichotomy h0 hh with h|h <;> linarith [goldenRatio_sq,one_lt_goldenRatio]

theorem head_desc (h : Twin x y) (hx : 0≤x) (hl : -1<y) (hu : y<φ)
    (m : ℕ) (hm : 3*x≤m) : Head x y := by
  induction m generalizing x y with
  | zero =>
    have he : x=0 := by norm_num at hm;linarith
    rw [h.eq_zero he,he];exact .empty
  | succ m ih =>
    rcases hx.eq_or_lt with rfl|hx
    · rw [h.eq_zero rfl];exact .empty
    have h1 := one_le_of_bounds h hx hl hu
    push_cast at hm
    rcases lt_trichotomy y τ with hy|rfl|hy
    · have h0 := ih (Twin.tau.mul h) (mul_nonneg tau_pos.le hx.le)
        (by nlinarith [phi_tau,goldenRatio_pos])
        (by nlinarith [goldenRatio_pos])
        (by nlinarith [tau_hi])
      simpa [← mul_assoc,phi_tau,goldenConj_mul_goldenRatio] using Head.low h0
    · have hh := h.symm.unique Twin.tau
      linarith [goldenRatio_pos]
    · have hp : 0<(-φ)^2 := by rw [neg_sq];exact sq_pos_of_pos goldenRatio_pos
      have h2 : (-φ)^2*(τ-1) = -1 := by
        linear_combination φ*phi_tau - goldenRatio_sq
      have h3 : (-φ)^2*(φ-1) = φ := by
        linear_combination φ*goldenRatio_sq
      have h0 := ih ((Twin.tau.pow 2).mul (h.sub Twin.one))
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1))
        (by linarith [mul_lt_mul_of_pos_left hy hp])
        (by linarith [mul_lt_mul_of_pos_left hu hp])
        (by nlinarith [tau_sq,tau_pos,mul_nonneg tau_pos.le (sub_nonneg.mpr h1)])
      have e1 : 1+φ^2*(τ^2*(x-1))=x := by
        rw [← mul_assoc,← mul_pow,phi_tau];ring
      have e2 : 1+ψ^2*((-φ)^2*(y-1))=y := by
        rw [← mul_assoc,← mul_pow,mul_neg,goldenConj_mul_goldenRatio];ring
      simpa only [e1,e2] using Head.high h0

theorem head_iff : Head x y ↔ Twin x y ∧ 0≤x ∧ -1<y ∧ y<φ := by
  refine ⟨Head.bounds,fun ⟨h,hx,hl,hu⟩ => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge (3*x)
  exact head_desc h hx hl hu m hm

theorem head0_iff : Head0 x y ↔ Head x y ∧ y<τ := by
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact ⟨.low h,by nlinarith [h.bounds.2.2.1,goldenConj_neg]⟩
  rintro ⟨h,hy⟩
  obtain ⟨ht,hx,hl,_⟩ := h.bounds
  refine ⟨τ*x,-φ*y,head_iff.mpr ⟨Twin.tau.mul ht,mul_nonneg tau_pos.le hx,
    by nlinarith [phi_tau,goldenRatio_pos],by nlinarith [goldenRatio_pos]⟩,?_,?_⟩
  · rw [← mul_assoc,phi_tau,one_mul]
  rw [← mul_assoc,mul_neg,goldenConj_mul_goldenRatio,neg_neg,one_mul]

end Phi
