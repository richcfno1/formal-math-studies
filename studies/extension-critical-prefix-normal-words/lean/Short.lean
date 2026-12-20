import Product

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def Short (L : ℕ) (w : Word n) : Prop :=
  Normal w ∧ ∃ k < L, ones w (n-k) k = ones w 0 (k+1)

def Small (k t : ℕ) (w : Word n) : Prop :=
  Normal w ∧ High (n-k) k t w ∧ ones w 0 (k+1) = t

theorem small_low {k b t : ℕ} (h : b*(k+1) ≤ n) {w : Word n}
    (g : Small k t w) : Low k t b w := by
  intro j hj
  have lt := Nat.mul_le_mul_right (k+1) hj
  rw [Nat.succ_mul] at lt
  have e := g.1 _ _ (lt.trans h)
  rw [g.2.2] at e
  exact Nat.not_le_of_gt (Nat.lt_succ_of_le e)

theorem small_est {k b : ℕ} {ε : ℝ} (h : b*(k+1)+k ≤ n) (hk : k+k ≤ n)
    (hb : exp (-(b:ℝ) * (1/2 * ε)) ≤ prob (n := n) Normal * ε) (t : ℕ) :
    prob (n := n) (Small k t) ≤ prob (n := n) Normal * ε := by
  rcases le_total (prob (n := n) (High (n-k) k t)) ε with l|l
  · refine le_trans (prob_le (B := fun w => Normal w ∧ High (n-k) k t w) fun w g => ⟨g.1,g.2.1⟩) ?_
    exact le_trans (short_harris hk t) (mul_le_mul_of_nonneg_left l (prob_nonneg _))
  refine le_trans (prob_le (fun w g => small_low (b := b) (by omega) g)) ?_
  refine (low_prob h t).trans (le_trans ?_ hb)
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left l (by norm_num)) (by simp)

theorem short_est {L b : ℕ} {ε : ℝ} (h : b*L+L ≤ n) (hl : L+L ≤ n)
    (hb : exp (-(b:ℝ) * (1/2 * ε)) ≤ prob (n := n) Normal * ε) :
    prob (n := n) (Short L) ≤ (L:ℝ)^2 * (prob (n := n) Normal * ε) := by
  let s := range L ×ˢ range L
  have u : prob (n := n) (Short L) ≤ ∑ p ∈ s, prob (n := n) (Small p.1 p.2) := by
    apply union_bound s (Short L) (fun p => Small p.1 p.2)
    rintro w ⟨hw,k,hk,eq⟩
    have bound := ones_le w (s := n-k) (k := k) (by omega)
    exact ⟨(k,ones w (n-k) k),by simp [s]; omega,hw,le_rfl,eq.symm⟩
  refine u.trans ?_
  calc
    _ ≤ ∑ _p ∈ s, prob (n := n) Normal * ε := by
      apply sum_le_sum
      intro p hp
      have hk := mem_range.mp (mem_product.mp hp).1
      have lt := Nat.mul_le_mul_left b (show p.1+1 ≤ L from hk)
      exact small_est (b := b) (by omega) (by omega) hb _
    _ = _ := by simp [s,pow_two]

end
end PN
