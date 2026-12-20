import Poles

noncomputable section
namespace Leaf
open Polynomial Finset

/-- The numerator is allowed arbitrary complex coefficients. The equality is
    required on the open unit disk with unconditional convergence. -/
def Represents (k : ℕ) (f : ℂ[X]) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (series (2^k) q) (f.eval q / aeval q (D k))

def poly (k : ℕ) := (numerator k).map (algebraMap ℤ ℂ)

def printed (n : ℕ) : ℂ[X] :=
  ∑ i ∈ range (n-2+1), C (((n-2).choose i : ℂ)*(-1)^i) * X^(n*i)

def diff (f : ℂ[X]) := f - reflect (f.natDegree + 1) f

def Claim (k : ℕ) : Prop :=
  ∃ f : ℂ[X], Represents k f ∧ diff f = printed (2^k)

def Conjecture71 : Prop := ∀ k : ℕ, 2 ≤ k → Claim k

theorem represents (k : ℕ) : Represents k (poly k) := by
  intro q b
  obtain ⟨L,h,u⟩ := evaluates k q b
  suffices (poly k).eval q / aeval q (D k) = L by rwa [this]
  rw [poly,eval_map,← aeval_def,← u,mul_comm,mul_div_cancel_right₀ _ (disk k b)]

theorem unique {k : ℕ} {f : ℂ[X]} (h : Represents k f) : f = poly k := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).image
    Complex.ofReal_injective.injOn).mono
  rintro _ ⟨x,⟨p,b⟩,rfl⟩
  have t : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg p.le]
  have g := (h x t).unique (represents k x t)
  exact (div_left_inj₀ (disk k t)).mp g

theorem degree_complex (k : ℕ) : (poly (k+1)).natDegree + 1 = (k+1)*2^k := by
  have u : Function.Injective (algebraMap ℤ ℂ) := by exact Int.cast_injective
  rw [poly,natDegree_map_eq_of_injective u,exact_degree,span_closed]

theorem true_relation (k : ℕ) :
    diff (poly (k+1)) = (T (k+1)).map (algebraMap ℤ ℂ) := by
  have u : Function.Injective (algebraMap ℤ ℂ) := by exact Int.cast_injective
  rw [diff,poly,natDegree_map_eq_of_injective u,← corrected_defect,defect]
  ext i
  simp only [coeff_sub,coeff_reflect,coeff_map,map_sub]

theorem printed_linear (n : ℕ) (h : 2 ≤ n) : (printed n).coeff 1 = 0 := by
  rw [printed,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow,ite_eq_right]
  by_cases g : i = 0
  · simp [g]
  have t : 2 ≤ n*i := h.trans (Nat.le_mul_of_pos_right n (by omega))
  omega

theorem actual_linear (k : ℕ) : (T (k+1)).coeff 1 = -(2:ℤ)^k := by
  induction k with
  | zero => simp [T_first,T_zero,coeff_one]
  | succ k ih =>
    have u : 1 ≠ 2^(k+1) := ne_of_lt (Nat.one_lt_pow (by omega) (by decide))
    rw [T_first (k+1),ite_eq_right u,ih,pow_succ (2:ℤ)]
    ring

theorem refuted (k : ℕ) (h : 1 ≤ k) : ¬Claim k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rintro ⟨f,u,v⟩
  have e := printed_linear (2^(k+1)) (Nat.one_lt_pow (by omega) (by decide))
  rw [unique u,true_relation] at v
  rw [← v,coeff_map,actual_linear] at e
  simp at e

theorem conjecture : ¬ Conjecture71 := fun h => refuted 2 (by decide) (h 2 le_rfl)
end Leaf
