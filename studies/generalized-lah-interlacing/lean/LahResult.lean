import Polynomial
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

variable {l r k : ℕ}

theorem Roots.complex (h : Roots n p u) (z : ℂ)
    (hz : (p.map Complex.ofRealHom).IsRoot z) : ∃ i < n, z = (u i : ℂ) := by
  obtain ⟨c,hc,rfl⟩ := h.repr
  rw [IsRoot,factors,Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_C,
    eval_mul,eval_C,eval_prod] at hz
  have hne : Complex.ofRealHom c ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hne)
  exact ⟨i,mem_range.mp hi,by simpa [sub_eq_zero] using he⟩

theorem Roots.simple (h : Roots n p u) (hi : i < n) :
    rootMultiplicity (u i) p = 1 := by
  let q := ∏ j ∈ (range n).erase i, (X - C (u j))
  obtain ⟨c,hc,hp⟩ := h.repr
  have hq : ¬(C c*q).IsRoot (u i) := by
    rw [IsRoot,eval_mul,eval_C]
    apply mul_ne_zero hc.ne'
    rw [show q = _ from rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (h.ne hi (mem_range.mp hj) hne.symm)
  have he : p = (X-C (u i))*(C c*q) := by
    rw [hp,factors,← mul_prod_erase _ _ (mem_range.mpr hi),mul_left_comm]
  have hn := h.nonzero
  rw [he] at hn ⊢
  rw [rootMultiplicity_mul hn,rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero hq,add_zero]

theorem zero_power (r : ℕ) : rootMultiplicity 0 (X^r : ℝ[X]) = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,rootMultiplicity_mul (by simp),ih]
    simpa using rootMultiplicity_X_sub_C_self (x:=(0:ℝ))

theorem multiplicities (hl : 0 < l) (hr : 0 < r) (hn : r ≤ n) :
    rootMultiplicity 0 (lahPolynomial l r n) = r ∧
      ∃ u, Roots (n-r) (normalized l r (n-r)) u ∧
        ∀ i < n-r, rootMultiplicity (u i) (lahPolynomial l r n) = 1 := by
  obtain ⟨u,v,h,_⟩ := (lah_parameters hl hr).invariant (n-r)
  change Roots _ (normalized l r (n-r)) _ at h
  have hz : (X:ℝ[X])^r * normalized l r (n-r) ≠ 0 :=
    mul_ne_zero (by simp) h.nonzero
  rw [formula28 hl hr hn,rootMultiplicity_mul hz,zero_power,
    rootMultiplicity_eq_zero (show ¬(normalized l r (n-r)).IsRoot 0 from h.zero.ne'),add_zero]
  refine ⟨rfl,u,h,fun i hi => ?_⟩
  have hn' : ¬(X^r : ℝ[X]).IsRoot (u i) := by
    rw [IsRoot,eval_pow,eval_X]
    exact pow_ne_zero _ (h.neg hi).ne
  rw [rootMultiplicity_mul hz,rootMultiplicity_eq_zero hn',zero_add,h.simple hi]

theorem strict_interlacing (hl : 0 < l) (hr : 0 < r) (hn : r ≤ n) :
    ∃ u w, Roots (n-r) (normalized l r (n-r)) u ∧
      Roots (n+1-r) (normalized l r (n+1-r)) w ∧
      ∀ i < n-r, w i < u i ∧ u i < w (i+1) := by
  rw [show n+1-r=n-r+1 by omega]
  exact interlacing (lah_parameters hl hr) (n-r)

theorem conjecture10 (l r n : ℕ) (hl : 1 ≤ l) (hr : 1 ≤ r) (hn : r ≤ n)
    (z : ℂ) (hz : ((lahPolynomial l r n).map Complex.ofRealHom).IsRoot z) :
    ∃ x : ℝ, x ≤ 0 ∧ z = (x:ℂ) := by
  rw [formula28 hl hr hn,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    IsRoot,eval_mul,eval_pow,eval_X] at hz
  by_cases he : z=0
  · exact ⟨0,le_rfl,by simp [he]⟩
  obtain ⟨u,v,h,_⟩ := (lah_parameters hl hr).invariant (n-r)
  obtain ⟨i,hi,hz'⟩ := h.complex z ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ he))
  exact ⟨u i,(h.neg hi).le,hz'⟩

end Lah
