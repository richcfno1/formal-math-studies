import Arithmetic

namespace Center

theorem inverse_identity {A : M} (h : valid A) (hc : A.p+A.r=2*A.q) :
    2*A.q^3*A.r=1+A.p*(A.q^2*A.r+A.p*A.s^2-2*A.s*det A) := by
  have hu := h.2.2.2.2.2.2
  unfold det at hu ⊢
  linear_combination hu - A.q^2*A.r*hc

theorem parameters {A : M} (h : valid A) {a d : ℤ} (hc : A.p+A.r=2*A.q)
    (he : d*A.p=2*a*A.r+2*A.s-A.r) :
    ∃! n, a=initial A n ∧ d=delta A n := by
  have hc₀ := constructed h hc 0
  simp only [initial,delta,mul_zero,zero_add] at hc₀
  have hi := inverse_identity h hc
  let n := (d-offset A)*A.q^3-(a-start A)*(A.q^2*A.r+A.p*A.s^2-2*A.s*det A)
  have hx : a=initial A n := by
    unfold n initial
    linear_combination -A.q^3*he + A.q^3*hc₀ - (a-start A)*hi
  have hp : 0 < A.p := lt_trans h.2.1 h.1
  refine ⟨n,⟨hx,?_⟩,?_⟩
  · apply mul_right_cancel₀ hp.ne'
    rw [constructed h hc,← hx,he]
  · intro t ht
    have hh := ht.1.symm.trans hx
    unfold initial at hh
    exact mul_left_cancel₀ hp.ne' (add_right_cancel hh)

theorem characterization {w : List ℤ} (hw : good w) (hne : w ≠ []) {a d : ℤ} (ha : 2 ≤ a) :
    residual (mat (inner w a)) a d = 0 ↔
    balance (mat w)=0 ∧ ∃! n, a=initial (mat (wing w)) n ∧ d=delta (mat (wing w)) n := by
  have h := wing_valid hw hne
  rw [mat_inner,balanced_iff h ha,← wing_condition]
  constructor
  · rintro ⟨hc,he⟩
    exact ⟨hc,parameters h hc he⟩
  · rintro ⟨hc,n,⟨rfl,rfl⟩,_⟩
    exact ⟨hc,constructed h hc n⟩

end Center
