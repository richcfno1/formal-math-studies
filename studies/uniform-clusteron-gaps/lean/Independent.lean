import Potential

open Finset
namespace Clusteron
noncomputable section

def basisPoly (m j : ℕ) : P :=
  (Polynomial.X+1)^(m-j) * Polynomial.X^j

theorem basis_independent (m : ℕ) (c : ℕ → ℚ)
    (H : (∑ j ∈ range (m+1), Polynomial.C (c j)*basisPoly m j) = 0) :
    ∀ j, j ≤ m → c j = 0 := by
  induction m generalizing c with
  | zero =>
    simp [basisPoly] at H
    exact fun j hj => by rw [show j = 0 by omega];exact H
  | succ m ih =>
    let p : P := ∑ j ∈ range (m+1), Polynomial.C (c (j+1)) * basisPoly m j
    have step : p * Polynomial.X + Polynomial.C (c 0)*(Polynomial.X+1)^(m+1) = 0 := by
      rw [← H,sum_range_succ']
      unfold p
      rw [sum_mul]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        rw [basisPoly,basisPoly,Nat.succ_sub_succ_eq_sub,pow_succ Polynomial.X]
        ring
      · simp [basisPoly]
    have hc : c 0 = 0 := by
      have h := congrArg (Polynomial.eval 0) step
      simpa using h
    rw [hc,map_zero,zero_mul,add_zero] at step
    have hp : p = 0 := (mul_eq_zero.mp step).resolve_right Polynomial.X_ne_zero
    intro j hj
    cases j with
    | zero => exact hc
    | succ j => exact ih (fun j => c (j+1)) hp j (by omega)

theorem clear_term (m j : ℕ) (hj : j ≤ m) :
    atom (m+2) 1 (1+j) * (lin 1^(m+1) * lin 0^(m+1)) = embed (basisPoly m j) := by
  have A (x : K) (hx : x ≠ 0) (a b : ℕ) (h : a+b = m+1) :
      x⁻¹ ^ a * x ^ (m+1) = x^b := by
    rw [← h,pow_add,← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hx),one_mul]
  have h0 : lin 0 = embed Polynomial.X := by simp [lin,factor]
  have h1 : lin 1 = embed (Polynomial.X+1) := by simp [lin,factor]
  rw [atom,sub_self,basisPoly,map_mul,map_pow,map_pow,← h0,← h1,
    mul_mul_mul_comm,A _ (lin_ne _) (1+j) (m-j) (by omega),
    A _ (lin_ne _) _ j (by omega)]

theorem atom_independent (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℚ)
    (H : (∑ r ∈ Ico 1 n, scalar (c r)*atom n 1 r) = 0) :
    ∀ r ∈ Ico 1 n, c r = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  rw [sum_Ico_eq_sum_range,show m+2-1=m+1 by omega] at H
  have h0 : (∑ j ∈ range (m+1), Polynomial.C (c (1+j))*basisPoly m j) = 0 := by
    apply embed_inj
    rw [map_sum,map_zero]
    let D := lin 1^(m+1) * lin 0^(m+1)
    have hh := congrArg (fun a : K => a*D) H
    rw [zero_mul,sum_mul] at hh
    rw [← hh]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [map_mul,embed_C,mul_assoc,clear_term m j (by omega)]
  intro r hr
  rw [mem_Ico] at hr
  have h := basis_independent m (fun j => c (1+j)) h0 (r-1) (by omega)
  rwa [show 1+(r-1)=r by omega] at h

end
end Clusteron
