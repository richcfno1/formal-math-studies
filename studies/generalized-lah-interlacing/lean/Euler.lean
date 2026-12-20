import Signs
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

def E (a : ℝ) (p : ℝ[X]) : ℝ[X] := X * derivative p + C a * p

theorem E_coeff (a : ℝ) (p : ℝ[X]) (k : ℕ) :
    (E a p).coeff k = (a+k) * p.coeff k := by
  cases k with
  | zero => simp [E]
  | succ k =>
    rw [E,coeff_add,coeff_X_mul,coeff_derivative,coeff_C_mul,Nat.cast_succ]
    ring

theorem E_degree (a : ℝ) (p : ℝ[X]) : (E a p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [E_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

theorem E_zero (h : Roots n p u) (ha : 0 < a) : 0 < eval 0 (E a p) := by
  simpa [E] using mul_pos ha h.zero

def Shifts (n : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ i < n, u i < v i ∧ v i < u (i+1)

theorem Roots.E_root (h : Roots n p u) (a : ℝ) (hi : i < n) :
    (-1:ℝ)^(n-(i+1)) * Polynomial.eval (u i) (E a p) < 0 := by
  rw [E,eval_add,eval_mul,eval_X,eval_mul,h.eval hi,mul_zero,add_zero,mul_left_comm]
  exact mul_neg_of_neg_of_pos (h.neg hi) (h.diff_sign hi)

theorem Roots.E_between (h : Roots n p u) (ha : 0 < a) (hi : i < n) :
    ∃ t, u i < t ∧ t < u (i+1) ∧ Polynomial.eval t (E a p) = 0 := by
  apply between _ (h.inc i (i+1) (by omega) hi) _ (h.E_root a hi)
  rcases (show i+1 ≤ n from hi).eq_or_lt with he | hl
  · rw [he,h.top,Nat.sub_self,pow_zero,one_mul]
    exact E_zero h ha
  rw [bracket hl]
  exact neg_pos.mpr (h.E_root a hl)

theorem locate (h : Nodes n u) (hz : 0 < eval 0 p) (hd : p.natDegree ≤ n)
    (he : ∀ i < n, ∃ t, u i < t ∧ t < u (i+1) ∧ eval t p = 0) :
    ∃ v, Roots n p v ∧ Shifts n u v := by
  classical
  let v (i : ℕ) : ℝ := if hi : i < n then (he i hi).choose else 0
  have hv (i : ℕ) (hi : i < n) : u i < v i ∧ v i < u (i+1) ∧ eval (v i) p = 0 := by
    simpa [v,hi] using (he i hi).choose_spec
  have hu : Nodes n v := by
    constructor
    · intro i j hij hj
      apply (hv i (by omega)).2.1.trans_le
      apply (h.mono hij hj).trans
      rcases hj.eq_or_lt with rfl | hl
      · simp [v,h.top]
      exact (hv j hl).1.le
    simp [v]
  exact ⟨v,recover hu hz hd (fun i hi => (hv i hi).2.2),
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.1⟩⟩

theorem Roots.shift (h : Roots n p u) (ha : 0 < a) :
    ∃ v, Roots n (E a p) v ∧ Shifts n u v :=
  locate h.toNodes (E_zero h ha) (h.degree ▸ E_degree a p) (fun _ hi => h.E_between ha hi)

end Lah
