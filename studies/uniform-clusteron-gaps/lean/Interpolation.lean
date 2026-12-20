import Separation

open Finset
namespace Clusteron
noncomputable section

def normFactor (n j : ℕ) : ℚ :=
  ∏ i ∈ (range n).erase j, ((i:ℚ)-j)
def weight (n j : ℕ) := (normFactor n j)⁻¹

def nodePoly (n : ℕ) (y : ℤ) (j : ℕ) : P :=
  ∏ i ∈ (range n).erase j, factor (y+i)

def interp (n : ℕ) (y : ℤ) : P :=
  ∑ j ∈ range n, Polynomial.C (weight n j * (((n-1:ℕ):ℚ)-j)^(n-1)) *
    nodePoly n y j

theorem norm_ne (n j : ℕ) : normFactor n j ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_
  exact_mod_cast (mem_erase.mp hi).1

theorem node_at (n j : ℕ) (y : ℤ) : Polynomial.eval (-(y:ℚ)-j) (nodePoly n y j) =
    normFactor n j := by
  rw [nodePoly,Polynomial.eval_prod,normFactor]
  refine prod_congr rfl fun i _ => ?_
  simp [factor]
  ring

theorem node_away {n i j : ℕ} (hi : i < n) (hne : i ≠ j) (y : ℤ) :
    Polynomial.eval (-(y:ℚ)-i) (nodePoly n y j) = 0 := by
  rw [nodePoly,Polynomial.eval_prod]
  refine prod_eq_zero (mem_erase.mpr ⟨hne,mem_range.mpr hi⟩) ?_
  simp [factor]

theorem interp_at {n i : ℕ} (hi : i < n) (y : ℤ) :
    Polynomial.eval (-(y:ℚ)-i) (interp n y) = (((n-1:ℕ):ℚ)-i)^(n-1) := by
  rw [interp,Polynomial.eval_finsetSum,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [Polynomial.eval_mul,Polynomial.eval_C,node_at,weight,
      mul_right_comm,inv_mul_cancel₀ (norm_ne _ _),one_mul]
  intro j _ hji
  rw [Polynomial.eval_mul,node_away hi (Ne.symm hji),mul_zero]

theorem interp_degree (n : ℕ) (y : ℤ) : (interp n y).natDegree ≤ n-1 := by
  unfold interp
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply le_trans (Polynomial.natDegree_C_mul_le _ _)
  unfold nodePoly
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  simp only [factor,Polynomial.natDegree_X_add_C]
  simp [card_erase_of_mem hj]

theorem interpolation {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    factor (y+↑(n-1)) ^ (n-1) = interp n y := by
  let f (i : Fin n) := -(y:ℚ)-(i.val:ℚ)
  have hin : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hh := sub_right_injective he
    exact_mod_cast hh
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hin
  · intro i
    rw [Polynomial.eval_sub,sub_eq_zero,interp_at i.isLt,Polynomial.eval_pow]
    congr 1
    simp [factor,f]
    ring
  · apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
    rw [Fintype.card_fin]
    refine max_lt (lt_of_le_of_lt Polynomial.natDegree_pow_le ?_) (lt_of_le_of_lt
      (interp_degree _ _) (by omega))
    rw [factor,Polynomial.natDegree_X_add_C,Nat.mul_one]
    omega

end
end Clusteron
