import AnalBinom
noncomputable section
namespace Score
open Finset

def scaled (a : ℕ → ℕ) (n : ℕ) : ℝ := a n/(4:ℝ)^n
def mass (a : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, scaled a j

theorem scaled_nn (a : ℕ → ℕ) (n : ℕ) : 0 ≤ scaled a n := by unfold scaled;positivity

theorem mass_nn (a : ℕ → ℕ) (n : ℕ) : 0 ≤ mass a n :=
  sum_nonneg fun j _ => scaled_nn a j

theorem mass_mono (a : ℕ → ℕ) : Monotone (mass a) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => scaled_nn a k)

theorem scaled_conv (a : ℕ → ℕ) (n : ℕ) :
    scaled (conv a a) n = ∑ j ∈ range (n+1), scaled a j * scaled a (n-j) := by
  unfold scaled conv
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [Nat.cast_mul,div_mul_div_comm,← pow_add,show j+(n-j)=n by omega,div_eq_mul_inv]

theorem mass_conv (a : ℕ → ℕ) (n : ℕ) :
    mass (conv a a) n = ∑ j ∈ range n, scaled a j * mass a (n-j) := by
  simp only [mass,scaled_conv]
  rw [sum_range_diag_flip n (fun i j => scaled a i * scaled a j)]
  simp only [mul_sum]

theorem mass_lower (a : ℕ → ℕ) (n : ℕ) : mass (conv a a) n ≤ mass a n ^ 2 := by
  rw [mass_conv,sq]
  nth_rw 1 [mass]
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mass_mono a (Nat.sub_le n i)) (scaled_nn a i)

theorem mass_upper (a : ℕ → ℕ) (n : ℕ) : mass a n ^ 2 ≤ mass (conv a a) (2*n) := by
  rw [mass_conv,sq]
  nth_rw 1 [mass]
  rw [sum_mul]
  refine le_trans (b:=∑ j ∈ range n, scaled a j * mass a (2*n-j)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (mass_mono a (by omega)) (scaled_nn a _)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ 2*n))
      (fun j _ _ => mul_nonneg (scaled_nn _ _) (mass_nn _ _))

theorem mass_sandwich {a : ℕ → ℕ} (h : Estimates a) (n : ℕ) :
    (n:ℝ) ≤ mass a n ^ 4 ∧ mass a n ^ 4 ≤ 1024*n := by
  rw [show 4=2*2 by decide,pow_mul]
  constructor
  · have h0 : (n:ℝ) = ∑ _ ∈ range n, (1:ℝ) := by simp
    rw [h0]
    refine le_trans (b:=mass (conv (conv a a) (conv a a)) n) ?_
      ((mass_lower _ n).trans (pow_le_pow_left₀ (mass_nn _ _) (mass_lower a n) _))
    apply sum_le_sum
    intro i _
    rw [scaled,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast fourth_lo h i
  · refine (pow_le_pow_left₀ (sq_nonneg _) (mass_upper a n) _).trans
      ((mass_upper _ _).trans ?_)
    have e : (∑ _ ∈ range (2*(2*n)), (4:ℝ)^4) = 1024*n := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring
    rw [← e]
    apply sum_le_sum
    intro i _
    rw [scaled,div_le_iff₀ (by positivity),mul_comm,← pow_add]
    exact_mod_cast fourth_hi h i

theorem prefix_eq (a : ℕ → ℕ) (n : ℕ) :
    (prefixMass a n : ℝ) = mass a n * 4^n := by
  rw [mass,sum_mul,prefixMass,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have hh := mem_range.mp hi
  rw [scaled,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  push_cast
  rw [mul_assoc,← pow_add,show n-i+i=n by omega]

theorem mark_sandwich {a : ℕ → ℕ} (h : Estimates a) (n : ℕ) :
    mass a n ≤ 4*(n*scaled a n) ∧ n*scaled a n ≤ mass a n := by
  have f : (prefixMass a n:ℝ) ≤ 4*(n*(a n:ℝ)) := by exact_mod_cast h.marklo n
  have g : (n:ℝ)*(a n:ℝ) ≤ (prefixMass a n:ℝ) := by exact_mod_cast h.markhi n
  rw [prefix_eq] at f g
  rw [scaled,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨f,g⟩

end Score
