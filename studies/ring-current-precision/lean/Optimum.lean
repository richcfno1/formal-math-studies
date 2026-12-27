import Design

/-! The sharp force-noise tradeoff, gap and uniqueness in either direction. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

variable (P : Profile ι) (B : Rates ι) {k : ℝ}

def defect (P : Profile ι) (B : Rates ι) (k : ℝ) :=
  ∑ i, loss (P.p i) (potential P B i) (center P k i)

theorem defect_nn (k : ℝ) : 0 ≤ defect P B k :=
  sum_nonneg (fun i _ => loss_nn (P.pos i) ((legal P B).1 i) _)

theorem defect_zero (hk : 0 < k) : defect P B k = 0 ↔ B = design P hk := by
  constructor
  · intro he
    apply potential_inj P
    rw [center_exact]
    funext i
    have h := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => loss_nn (P.pos j) ((legal P B).1 j) (center P k j))).mp he i (mem_univ _)
    exact (loss_eq (P.pos i) ((legal P B).1 i)).mp h
  rintro rfl
  unfold defect
  exact sum_eq_zero fun i _ =>
    (loss_eq (P.pos i) ((legal P _).1 i)).mpr (congrFun (center_exact P hk) i)

theorem robust (hk : 0 < k) :
    value P k + defect P B k ≤ noise P B + 2*k*affinity B := by
  rw [affinity_eq P,noise_eq]
  unfold value defect budget score
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => local_gap hk (P.pos i) ((legal P B).1 i)

theorem primal_gap (hk : 0 < k) (ha : affinity B ≤ demand P k) :
    frontier P k + defect P B k ≤ noise P B := by
  have h := robust P B hk
  rw [value_eq] at h
  linarith only [h,mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*k by linarith)]

theorem dual_gap (hk : 0 < k) (hn : noise P B ≤ frontier P k) :
    demand P k + defect P B k / (2*k) ≤ affinity B := by
  have h := robust P B hk
  rw [value_eq] at h
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [h,hn]

theorem pareto (hk : 0 < k) :
    (affinity B ≤ demand P k ∧ noise P B ≤ frontier P k) ↔ B = design P hk := by
  constructor
  · rintro ⟨ha,hn⟩
    exact (defect_zero P B hk).mp (le_antisymm
      (by linarith only [primal_gap P B hk ha,hn]) (defect_nn P B k))
  rintro rfl
  exact ⟨(design_affinity P hk).le,(design_noise P hk).le⟩

theorem optimal {A : ℝ} (ha : 0 < A) :
    ∃! B : Rates ι, affinity B = A ∧ ∀ C : Rates ι, affinity C ≤ A → noise P B ≤ noise P C := by
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := calibrate P ha
  refine ⟨design P hk,⟨(design_affinity P hk).trans hk',?_⟩,?_⟩
  · intro C hc
    rw [design_noise]
    have h := primal_gap P C hk (hc.trans_eq hk'.symm)
    linarith [defect_nn P C k]
  intro C hc
  apply (pareto P C hk).mp
  rw [← design_noise P hk,hk']
  exact ⟨hc.1.le,hc.2 _ ((design_affinity P hk).trans hk').le⟩
end RingFlow
