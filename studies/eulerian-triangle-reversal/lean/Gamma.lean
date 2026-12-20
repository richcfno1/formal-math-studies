import Jacobi
open Finset
namespace EulerGamma
noncomputable section

def G (r : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,k,j => if k=0 ∧ j=0 then 1 else 0
  | n+1,k,j =>
    k * G r n (k-1) j + (k+1:ℝ)*G r n k j +
      if j=0 then 0 else ((k:ℝ)+1+r)*G r n (k+1) (j-1)

theorem outside (r : ℝ) (n k j : ℕ) (h : n < k+2*j) : G r n k j = 0 := by
  induction n generalizing k j with
  | zero =>
    rw [G,ite_eq_right (by omega)]
  | succ n ih =>
    rw [G,ih _ _ (show n < k-1+2*j by omega),ih k j (by omega)]
    split
    · ring
    · rw [ih _ _ (by omega)]
      ring

theorem nonneg {r : ℝ} (hr : -1 ≤ r) (n k j : ℕ) : 0 ≤ G r n k j := by
  induction n generalizing k j with
  | zero => rw [G]; split <;> norm_num
  | succ n ih =>
    have hm : 0 ≤ (k:ℝ)+1+r := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    rw [G]
    apply add_nonneg (add_nonneg (mul_nonneg (by positivity) (ih _ _))
      (mul_nonneg (by positivity) (ih _ _)))
    split
    · exact le_rfl
    exact mul_nonneg hm (ih _ _)

theorem first (r : ℝ) (n : ℕ) : G r n 0 0 = 1 := by
  induction n with
  | zero => simp [G]
  | succ n ih => rw [G]; simp [ih]

theorem gamma_iff (r : ℝ) : (∀ n j, 0 ≤ G r n 0 j) ↔ -1 ≤ r := by
  refine ⟨fun h => ?_,fun h _ _ => nonneg h _ _ _⟩
  have e := h 2 1
  norm_num [G] at e
  linarith

theorem integral (r : ℝ) (h : ∃ a : ℕ, r+1 = a) (n k j : ℕ) :
    ∃ a : ℕ, G r n k j = a := by
  obtain ⟨a,ha⟩ := h
  induction n generalizing k j with
  | zero =>
    rw [G]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (k-1) j
    obtain ⟨y,hy⟩ := ih k j
    obtain ⟨z,hz⟩ := ih (k+1) (j-1)
    rw [G,hx,hy,hz]
    split
    · exact ⟨k*x+(k+1)*y,by push_cast; ring⟩
    · exact ⟨k*x+(k+1)*y+(k+a)*z,by push_cast; rw [← ha]; ring⟩

end
end EulerGamma
