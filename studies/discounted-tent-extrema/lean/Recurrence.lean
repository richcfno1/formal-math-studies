import Probes
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! The obstructed case occurs on a dense intersection of open sets. -/

noncomputable section
namespace Tent
open Set

def Visit (N : ℕ) : Set ℝ :=
  (Icc (0:ℝ) 1)ᶜ ∪ ⋃ i : ℕ, {p | N ≤ i ∧ clearance (orbit p i) < (1/2:ℝ)^N}

theorem continuous_orbit (n : ℕ) : Continuous (fun p => orbit p n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simp only [orbit,fold]
    exact (continuous_const.mul ih).min (continuous_const.sub (continuous_const.mul ih))

theorem visit_open (N : ℕ) : IsOpen (Visit N) := by
  apply IsOpen.union isClosed_Icc.isOpen_compl
  apply isOpen_iUnion
  intro i
  by_cases hi : N ≤ i
  · simp only [hi,true_and]
    exact isOpen_lt (continuous_const.sub (continuous_const.mul (continuous_orbit i))).abs
      continuous_const
  simp [hi]

theorem visit_dense (N : ℕ) : Dense (Visit N) := by
  rw [Metric.dense_iff]
  intro p r hr
  by_cases hp : p ∈ Icc (0:ℝ) 1
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ)<1)
    have hm := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show n ≤ n+N by omega)).trans_lt hn
    have hy : UnitPt (1/2) := by constructor <;> norm_num
    obtain ⟨_,ho,hd,_⟩ := pull_props p hy (n+N)
    refine ⟨pull p (1/2) (n+N),?_,Or.inr (mem_iUnion.mpr ⟨n+N,by omega,?_⟩)⟩
    · rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,hd]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
        (distance_max (orbit_unit hp _) hy)) hm
    rw [ho,clearance]
    norm_num
  exact ⟨p,Metric.mem_ball_self hr,Or.inl hp⟩

theorem recurrent_dense : Dense (⋂ N, Visit N) :=
  dense_iInter_of_isOpen_nat visit_open visit_dense

theorem zero_orbit (p : ℝ) (j : ℕ) (hj : orbit p j = 0) {i : ℕ} (hi : j ≤ i) :
    orbit p i = 0 := by
  induction i, hi using Nat.le_induction with
  | base => exact hj
  | succ _ _ ih => rw [orbit,ih,fold_left (by norm_num : (0:ℝ) ≤ 1/2)]; ring

theorem visit_gives_failure {p : ℝ} (hp : UnitPt p) (hv : p ∈ ⋂ N, Visit N) :
    Regular p ∧ ¬Separated p := by
  have h (n : ℕ) : ∃ i, n ≤ i ∧ clearance (orbit p i) < (1/2:ℝ)^n := by
    have ht : p ∈ Visit n := mem_iInter.mp hv n
    exact mem_iUnion.mp (ht.resolve_left (show ¬p ∈ (Icc (0:ℝ) 1)ᶜ from fun hn => hn hp))
  constructor
  · intro j
    by_contra! hz
    unfold clearance at hz
    have he : 1-2*orbit p j = 0 := abs_nonpos_iff.mp hz
    have h0 : orbit p (j+2) = 0 := by
      rw [orbit,orbit,show orbit p j = 1/2 by linarith]; norm_num [fold]
    obtain ⟨i,hi,hk⟩ := h (j+2)
    rw [zero_orbit p (j+2) h0 hi,clearance] at hk
    norm_num at hk
    exact hk.not_ge (pow_le_one₀ (by norm_num) (by norm_num))
  rintro ⟨n,hn⟩
  obtain ⟨i,_,hi⟩ := h n
  exact hi.not_ge (hn i)

theorem local_obstruction {a b : ℝ} (ha : 0 ≤ a) (hh : a < b) (hb : b ≤ 1) :
    ∃ p ∈ Ioo a b, Regular p ∧ ¬Separated p := by
  obtain ⟨p,hp,hv⟩ := recurrent_dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hh)
  exact ⟨p,hp,visit_gives_failure ⟨ha.trans hp.1.le,hp.2.le.trans hb⟩ hv⟩

end Tent
