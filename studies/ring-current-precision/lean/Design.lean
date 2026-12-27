import Scalar

/-! Exact resource matching by a single scalar parameter. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

open Set
def center (P : Profile ι) (k : ℝ) (i : ι) := root k (P.p i)
def demand (P : Profile ι) (k : ℝ) := budget P (center P k)
def frontier (P : Profile ι) (k : ℝ) := ∑ i, P.p i * span k (P.p i)
def value (P : Profile ι) (k : ℝ) := ∑ i, dual k (P.p i)
variable (P : Profile ι) {j k : ℝ}

omit [Nonempty ι] in
theorem center_legal (hk : 0 < k) : Legal P (center P k) :=
  ⟨fun i => root_pos hk (P.pos i),fun i => sub_pos.mpr (separated hk (P.pos i) (P.pos _))⟩

def design (hk : 0 < k) := recover P (center_legal P hk)

theorem center_exact (hk : 0 < k) : potential P (design P hk) = center P k :=
  recover_potential P _

theorem design_affinity (hk : 0 < k) : affinity (design P hk) = demand P k := by
  rw [affinity_eq P,center_exact]
  rfl

theorem design_noise (hk : 0 < k) : noise P (design P hk) = frontier P k := by
  rw [noise_eq,center_exact]
  exact sum_congr rfl fun _ _ => root_cost _ _

omit [Nonempty ι] in
theorem value_eq (k : ℝ) : value P k = frontier P k + 2*k*demand P k := by
  simp only [value,dual,frontier,demand,budget,center,sum_add_distrib,mul_sum]

theorem demand_strict (hj : 0 < j) (hj' : j < k) : demand P k < demand P j :=
  sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    force_strict (P.pos i) (root_pos hj (P.pos i)) (root_mono (P.pos i) hj hj')

theorem frontier_strict (hj : 0 < j) (hj' : j < k) : frontier P j < frontier P k := by
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  apply mul_lt_mul_of_pos_left _ (P.pos i)
  unfold span
  exact sqrt_lt_sqrt (by positivity) (by linarith)

omit [Nonempty ι] in
theorem demand_cont : ContinuousOn (demand P) (Ioi 0) := by
  unfold demand budget center
  apply continuousOn_finsetSum
  intro i _
  have hc : Continuous (fun k => root k (P.p i)) := by unfold root span;fun_prop
  apply ContinuousOn.log
  · exact (continuousOn_const.add hc.continuousOn).div hc.continuousOn fun _ hk =>
      (root_pos hk (P.pos i)).ne'
  intro k hk
  have hv := root_pos hk (P.pos i)
  exact (div_pos (add_pos (P.pos i) hv) hv).ne'

theorem crossing (B : Rates ι) : ∃ k, 0 < k ∧ demand P k = affinity B := by
  let v := potential P B
  let g := fun i => v i*(P.p i+v i)
  have hv : ∀ i, 0 < v i := (legal P B).1
  have hg (i) : 0 < g i := mul_pos (hv i) (add_pos (P.pos i) (hv i))
  obtain ⟨a,_,ha⟩ := exists_min_image univ g univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ g univ_nonempty
  have mono (i) {j k : ℝ} (hj : 0 < j) (hjk : j ≤ k) :
      force (P.p i) (root k (P.p i)) ≤ force (P.p i) (root j (P.p i)) := by
    rcases hjk.eq_or_lt with rfl|h
    · exact le_rfl
    exact (force_strict (P.pos i) (root_pos hj (P.pos i)) (root_mono (P.pos i) hj h)).le
  have sub : Set.Icc (g a) (g b) ⊆ Set.Ioi 0 := fun _ ht => (hg a).trans_le ht.1
  have hl : demand P (g b) ≤ affinity B := by
    rw [affinity_eq P]
    apply sum_le_sum
    intro i hi
    have h := mono i (hg i) (hb i hi)
    rw [show root (g i) (P.p i) = v i from root_inverse (P.pos i) (hv i)] at h
    exact h
  have hu : affinity B ≤ demand P (g a) := by
    rw [affinity_eq P]
    apply sum_le_sum
    intro i hi
    have h := mono i (hg a) (ha i hi)
    rw [show root (g i) (P.p i) = v i from root_inverse (P.pos i) (hv i)] at h
    exact h
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc' (ha b (mem_univ _))
    ((demand_cont P).mono sub) (show affinity B ∈ Set.Icc _ _ from ⟨hl,hu⟩)
  exact ⟨k,sub hk,he⟩

theorem calibrate {A : ℝ} (ha : 0 < A) : ∃! k, 0 < k ∧ demand P k = A := by
  obtain ⟨B,rfl⟩ := flat_exists (ι := ι) ha
  obtain ⟨k,hk,h⟩ := crossing P B
  refine ⟨k,⟨hk,h⟩,?_⟩
  rintro j ⟨hj,h'⟩
  rcases lt_trichotomy j k with hl|hl|hl
  · linarith [demand_strict P hj hl]
  · exact hl
  linarith [demand_strict P hk hl]
end RingFlow
