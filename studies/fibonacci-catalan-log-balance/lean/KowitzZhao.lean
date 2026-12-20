import Prefix
import Window

namespace CF
noncomputable section
open scoped goldenRatio

theorem a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rw [a,Finset.sum_range_succ]
  simp only [Nat.choose_self,Nat.sub_self,catalan_zero,one_mul,mul_one]
  exact Nat.add_pos_right _ (Nat.fib_pos.mpr hn)

theorem roots : ShiftRange φ ∧ SmallRange ψ := by
  have h := Real.goldenRatio_sq
  have i := Real.one_lt_goldenRatio
  have f := Real.one_sub_goldenConj
  have u : 3/2 ≤ φ := by nlinarith
  have v : φ ≤ 5/3 := by nlinarith
  exact ⟨⟨u,v⟩,by unfold SmallRange; constructor <;> linarith⟩

theorem triple (n : ℕ) (hn : 1 ≤ n) :
    a (n+1)^2 < a n * a (n+2) ∧ (n+1) * (a n * a (n+2)) < (n+2) * a (n+1)^2 := by
  by_cases t : n < 36
  · exact prefix_case n hn t
  have w := window roots.1 roots.2 n (by omega)
  have g : 0 < φ-ψ := by linarith [Real.goldenRatio_pos,Real.goldenConj_neg]
  have p : 0 < D φ ψ (n+1) := by
    rw [D,← a_eq]
    exact mul_pos (by exact_mod_cast a_pos _ (by omega)) g
  have nt : (36:ℝ) ≤ n := by exact_mod_cast (show 36 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith
  have l : D φ ψ (n+1)^2 < D φ ψ n * D φ ψ (n+2) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(n:ℝ)^2 by positivity)
    nlinarith only [w.1, sq_pos_of_pos p]
  have h : ((n:ℝ)+1)*(D φ ψ n * D φ ψ (n+2)) < ((n:ℝ)+2)*D φ ψ (n+1)^2 := by
    have r : 0 < (n:ℝ)^2-3*n-3 := by nlinarith
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)^2 by positivity)
    linear_combination ((n:ℝ)+1)*w.2 + D φ ψ (n+1)^2*r
  simp only [D,← a_eq] at l h
  have l' : (a (n+1):ℝ)^2 < (a n:ℝ)*a (n+2) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (φ-ψ)^2 by positivity)
    linear_combination l
  have h' : ((n:ℝ)+1)*((a n:ℝ)*a (n+2)) < ((n:ℝ)+2)*(a (n+1):ℝ)^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (φ-ψ)^2 by positivity)
    linear_combination h
  exact ⟨by exact_mod_cast l',by exact_mod_cast h'⟩

def LogBalanced (z : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < z n) ∧
  (∀ n : ℕ, 2 ≤ n → z n ^ 2 ≤ z (n-1)*z (n+1)) ∧
  (∀ n : ℕ, 2 ≤ n → (z (n-1)/(n-1).factorial)*(z (n+1)/(n+1).factorial) ≤
    (z n / n.factorial)^2)

theorem normalized (n : ℕ) (hn : 2 ≤ n) :
    ((a (n-1):ℝ)/(n-1).factorial)*((a (n+1):ℝ)/(n+1).factorial)
      < ((a n:ℝ)/n.factorial)^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hj : 1 ≤ j := by omega
  have r : ((j:ℝ)+1)*((a j:ℝ)*a (j+2)) < ((j:ℝ)+2)*(a (j+1):ℝ)^2 :=
    by exact_mod_cast (triple j hj).2
  rw [Nat.succ_sub_one,Nat.factorial_succ (j+1),Nat.factorial_succ j]
  push_cast
  have h : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp
  linarith

theorem kowitz_zhao : LogBalanced (fun n => (a n : ℝ)) := by
  refine ⟨fun n hn => Nat.cast_pos.mpr (a_pos n hn),?_,fun n hn => (normalized n hn).le⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  change (a (j+1):ℝ)^2 ≤ (a j:ℝ) * a (j+2)
  exact_mod_cast (triple j (by omega)).1.le

theorem explicit_statement :
    LogBalanced (fun n => ((∑ k ∈ Finset.range (n+1),
      n.choose k * Nat.fib k * catalan (n-k) : ℕ) : ℝ)) := kowitz_zhao

end
end CF
