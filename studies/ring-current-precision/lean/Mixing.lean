import Duality

/-! The optimal cost increases strictly with unequal occupation masses. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

structure Mixes (P Q : Profile ι) (T : ι → ι → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ T i j
  rows : ∀ i, ∑ j, T i j = 1
  cols : ∀ j, ∑ i, T i j = 1
  mean : ∀ i, ∑ j, T i j * P.p j = Q.p i

variable {P Q : Profile ι} {T : ι → ι → ℝ} {k : ℝ}

omit [Nonempty ι] in
theorem row_bound (m : Mixes P Q T) (hk : 0 < k) (i : ι) :
    dual k (Q.p i) ≤ ∑ j, T i j * dual k (P.p j) ∧
    (dual k (Q.p i) = ∑ j, T i j * dual k (P.p j) →
      ∀ j, 0 < T i j → P.p j = Q.p i) := by
  let g := fun j => dual k (Q.p i) + 2*span k (Q.p i)*(P.p j-Q.p i)
  have h (j) (_ : j ∈ univ) : T i j*g j ≤ T i j*dual k (P.p j) :=
    mul_le_mul_of_nonneg_left (supporting hk (P.pos j) (Q.pos i)) (m.nn i j)
  have he : ∑ j, T i j*g j = dual k (Q.p i) := by
    have hz (j) : T i j*g j = T i j*dual k (Q.p i) +
        2*span k (Q.p i)*(T i j*P.p j-T i j*Q.p i) := by unfold g;ring
    simp_rw [hz]
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,← sum_mul,m.rows,m.mean]
    ring
  rw [← he]
  refine ⟨sum_le_sum h,?_⟩
  intro ha j hj
  apply touching hk (P.pos j) (Q.pos i)
  exact mul_left_cancel₀ hj.ne' ((sum_eq_sum_iff_of_le h).mp ha j (mem_univ _))

omit [Nonempty ι] in
theorem mix_value (m : Mixes P Q T) (hk : 0 < k) :
    value Q k ≤ value P k ∧
    (value Q k = value P k → ∀ i j, 0 < T i j → P.p j = Q.p i) := by
  have hs : ∑ i, ∑ j, T i j * dual k (P.p j) = value P k := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,m.cols,one_mul]
  rw [← hs]
  have h (i) (_ : i ∈ univ) := (row_bound m hk i).1
  refine ⟨sum_le_sum h,?_⟩
  intro he i
  exact (row_bound m hk i).2 ((sum_eq_sum_iff_of_le h).mp he i (mem_univ _))

theorem profile_gap (P : Profile ι) (Q : Profile ι) (hk : 0 < k) (B : Rates ι)
    (ha : affinity B ≤ demand Q k) :
    frontier Q k + (value P k-value Q k) + defect P B k ≤ noise P B := by
  have he := value_eq Q k
  have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*k by positivity)
  linarith only [he,hh,robust P B hk]

theorem strict_mixing (m : Mixes P Q T) (hk : 0 < k)
    (hm : ∃ i j, 0 < T i j ∧ P.p j ≠ Q.p i)
    (B : Rates ι) (ha : affinity B ≤ demand Q k) : frontier Q k < noise P B := by
  obtain ⟨i,j,hij,hn⟩ := hm
  have he := (mix_value m hk).1.lt_of_ne fun eq => hn ((mix_value m hk).2 eq i j hij)
  linarith only [profile_gap P Q hk B ha,he,defect_nn P B k]

omit [Nonempty ι] in
theorem reordered (h : ∀ i, P.p i = Q.p i) (k : ℝ) :
    frontier P k = frontier Q k ∧ demand P k = demand Q k := by
  simp only [frontier,demand,budget,center,h,and_self]

end RingFlow
