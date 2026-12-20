import Source

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def C1 (c : ℕ → ℚ) : Prop := c 0= -1 ∧
  ∀ m, c (m+1)= -((m:ℚ)+1) * ∑ j ∈ range (m+1), b m j * c j

def C2 (M : ℕ → ℚ) : Prop := (∀ n, ledin M 0 n=1) ∧ ∀ m n,
  ledin M (m+1) n=((m:ℚ)+1)*(powers m (n+1)-∑ j ∈ range (m+1), b m j * ledin M j n)

def C3 (N : ℕ → ℚ) : Prop := (∀ n, ledin N 0 n=1) ∧ ∀ m n,
  ledin N (m+1) n=((m:ℚ)+1)*(powers m n-∑ j ∈ range (m+1), b m j * ledin N j n)

def C4 (M : ℕ → ℚ) : Prop := M 0=1 ∧
  ∀ m, M (m+1)=(-1:ℚ)^m*((m:ℚ)+1)*((∑ j ∈ range (m+1),(-1:ℚ)^j*b m j*M j)-1)

def C5 (N : ℕ → ℚ) : Prop := N 0=1 ∧
  ∀ m, N (m+1)=(-1:ℚ)^m*((m:ℚ)+1)*(∑ j ∈ range (m+1),(-1:ℚ)^j*b m j*N j)

theorem first : C1 K := by
  refine ⟨by simp [K,v_zero],fun m => ?_⟩
  simp only [K,v_rec,eval_smul,eval_sub,eval_zero_P,eval_finsetSum,
    smul_eq_mul,mul_neg,sum_neg_distrib]
  ring

theorem second : C2 (numbers U) := by
  refine ⟨fun n => by rw [expansion appU,u_zero,eval_one],fun m n => ?_⟩
  simp only [expansion appU]
  rw [u_rec,eval_smul,eval_sub,taylor_eval,←Nat.cast_succ (R:=ℚ) n,evaluates]
  simp only [eval_finsetSum,eval_smul,smul_eq_mul]

theorem third : C3 (numbers V) := by
  refine ⟨fun n => by rw [expansion appV,v_zero,eval_one],fun m n => ?_⟩
  simp only [expansion appV]
  rw [v_rec,eval_smul,eval_sub,evaluates]
  simp only [eval_finsetSum,eval_smul,smul_eq_mul]

theorem at_zero (M : ℕ → ℚ) (m : ℕ) : ledin M m 0=(-1:ℚ)^m*M m := by
  rw [ledin,sum_range_succ]
  have t : (∑ j ∈ range m,(-1:ℚ)^j * m.choose j * M j * (↑(0:ℕ):ℚ)^(m-j))=0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    simp [show m-i≠0 by omega]
  rw [t]
  simp

theorem signed (M : ℕ → ℚ) (m : ℕ) :
    (∑ j ∈ range (m+1), b m j * ledin M j 0) =
      ∑ j ∈ range (m+1),(-1:ℚ)^j*b m j*M j := by
  apply sum_congr rfl
  intro i _
  rw [at_zero]
  ring

theorem fourth {M : ℕ → ℚ} (p : C2 M) : C4 M := by
  refine ⟨by simpa [at_zero] using p.1 0,fun m => ?_⟩
  have e := p.2 m 0
  rw [at_zero,signed,show powers m (0+1)=1 by simp [powers],pow_succ] at e
  exact mul_left_cancel₀ (show (-1:ℚ)^m≠0 by simp) (by
    rw [←mul_assoc,←mul_assoc,←mul_pow]
    norm_num
    linarith)

theorem fifth {N : ℕ → ℚ} (p : C3 N) : C5 N := by
  refine ⟨by simpa [at_zero] using p.1 0,fun m => ?_⟩
  have e := p.2 m 0
  rw [at_zero,signed,show powers m 0=0 by simp [powers],pow_succ] at e
  exact mul_left_cancel₀ (show (-1:ℚ)^m≠0 by simp) (by
    rw [←mul_assoc,←mul_assoc,←mul_pow]
    norm_num
    linarith)

end
end Ledin
