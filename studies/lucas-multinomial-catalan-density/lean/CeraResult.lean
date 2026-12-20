import Integrality

noncomputable section
namespace Cera
open Finset Filter Topology

def factorial (U : Sequence) (n : ℕ) : ℤ := ∏ i ∈ range n, U (i+1)

def lucasnomial (U : Sequence) (l n : ℕ) : ℚ :=
  (factorial U ((l+1)*n) : ℚ) / (factorial U n:ℚ)^(l+1)

def catalan (U : Sequence) (l n : ℕ) : ℚ :=
  1 / (U (n+1):ℚ)^l * lucasnomial U l n

def multiple (U : Sequence) (l m n : ℕ) : Prop :=
  ∃ z : ℤ, catalan U l n = (factorial U m:ℚ) * z

variable {P Q : ℤ} {U : Sequence} {l n m : ℕ}

theorem abs_factorial (U : Sequence) (n : ℕ) : (factorial U n).natAbs = fac U n :=
  Int.natAbs_prod _ _

theorem Valid.factorial_nonzero (hu : Valid U) (n : ℕ) : factorial U n ≠ 0 :=
  Int.natAbs_pos.mp ((abs_factorial _ _).symm ▸ hu.fac_pos n)

theorem Valid.multiple_iff (hu : Valid U) (l m n : ℕ) :
    multiple U l m n ↔ denominator U l m n ∣ fac U ((l+1)*n) := by
  have h₁ : (factorial U n:ℚ) ≠ 0 := by exact_mod_cast hu.factorial_nonzero n
  have h₂ : (U (n+1):ℚ) ≠ 0 := by exact_mod_cast hu _ (Nat.succ_pos _)
  have he : denominator U l m n =
      (factorial U n ^ (l+1) * U (n+1)^l * factorial U m).natAbs := by
    simp only [Int.natAbs_mul,Int.natAbs_pow,abs_factorial,denominator]
  rw [he,← abs_factorial U ((l+1)*n),Int.natAbs_dvd_natAbs]
  unfold multiple catalan lucasnomial
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    field_simp at hz
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination hz
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz]
    push_cast
    field_simp

theorem Admissible.exceptional (h : Admissible U) (hl : 0 < l) (m : ℕ) :
    sparse (fun n => ¬multiple U l m n) := by
  simp_rw [h.1.multiple_iff]
  exact h.bad hl m

theorem simultaneous (h : Admissible U) (L m : ℕ) :
    DensityOne (fun n => ∀ l : ℕ, 1 ≤ l → l ≤ L → multiple U l m n) := by
  apply density_of_sparse
  let P := fun l n => 1 ≤ l ∧ ¬multiple U l m n
  have hs (l : ℕ) : sparse (P l) := by
    by_cases hl : 0 < l
    · exact (h.exceptional hl m).mono fun _ he => he.2
    · exact sparse_empty fun _ he => hl he.1
  apply (sparse_bound P hs (L+1)).mono
  intro n hn
  push Not at hn
  obtain ⟨k,hk₁,hk₂,hk₃⟩ := hn
  exact ⟨k,by omega,hk₁,hk₃⟩

theorem general (h : Admissible U) (hl : 1 ≤ l) :
    DensityOne (fun n => ∃ z : ℤ, catalan U l n = (z:ℚ)) := by
  apply density_of_sparse
  apply (h.exceptional hl 0).mono
  rintro n hn ⟨z,hz⟩
  exact hn ⟨z,by simpa [factorial] using hz⟩

theorem conjecture28 (P Q : ℤ) (U : Sequence) (h : DeltaRegular P Q U)
    (l : ℕ) (hl : 1 ≤ l) :
    Tendsto (fun N : ℕ => (count (fun n => ∃ z : ℤ, catalan U l n = (z:ℚ)) N:ℝ)/N)
      atTop (𝓝 1) :=
  general h.1.admissible hl

end Cera
