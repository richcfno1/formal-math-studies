import Flat

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {z : Table V} {p : ℝ}

def Admissible (z : Table V) (p : ℝ) : Prop :=
  (∀ i A, 0 ≤ z i A) ∧ (∀ i A, i ∉ A → z i A = 0) ∧
  (∑ A, marginal z A = 1) ∧
  ∀ i j, j ≠ i → ∑ A, z i A * hit j A = p * ∑ A, z i A

theorem marginal_eq (h : Admissible z p) (A : Finset V) :
    marginal z A = ∑ i, z i A := by
  exact sum_subset (subset_univ A) (fun i _ hi => h.2.1 i A hi)

theorem mean_row (h : Admissible z p) (i : V) :
    ∑ A, (A.card : ℝ) * z i A = (1 + m V * p) * ∑ A, z i A := by
  have e (A : Finset V) :
      (A.card : ℝ) * z i A = z i A + ∑ j, off i j * (z i A * hit j A) := by
    by_cases d : i ∈ A
    · have l (j : V) : off i j * (z i A * hit j A) =
          z i A * hit j A - (if i = j then z i A else 0) := by
        by_cases a : i = j
        · subst j; simp [off, hit, d]
        simp [off, a]
      simp only [l, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]
      simp [hit, mul_comm]
    simp [h.2.1 i A d]
  have g (j : V) : off i j * (∑ A, z i A * hit j A) =
      off i j * (p * ∑ A, z i A) := by
    by_cases d : j = i
    · simp [off, d]
    rw [h.2.2.2 i j d]
  simp_rw [e]
  rw [sum_add_distrib, Finset.sum_comm (f := fun A j => off i j * (z i A * hit j A))]
  simp_rw [← mul_sum, g]
  rw [← sum_mul, off_sum]
  ring

theorem admissible_budget (h : Admissible z p) : Budget z p := by
  refine ⟨fun A i _ => h.1 i A, h.2.2.1, ?_⟩
  have e := h.2.2.1
  simp only [marginal_eq h] at e
  simp only [marginal_eq h, mul_sum]
  rw [Finset.sum_comm]
  simp only [mean_row h, ← mul_sum]
  rw [Finset.sum_comm (f := fun i A => z i A), e, mul_one]

theorem uniform_strict {f : Equiv.Perm V → ℝ} {v : ℝ}
    (l : v ≤ uniform V f) (u : ∀ r, f r ≤ v) : ∀ r, f r = v := by
  have a : uniform V ((fun _ => v) - f) ≤ 0 := by
    rw [map_sub, uniform_prob.const]
    exact sub_nonpos.mpr l
  rw [uniform_apply] at a
  have e := nonpos_of_mul_nonpos_right a (inv_pos.mpr total_pos)
  have b (r : Equiv.Perm V) (_ : r ∈ univ) :
      0 ≤ ((fun _ => v) - f : Equiv.Perm V → ℝ) r := sub_nonneg.mpr (u r)
  intro r
  have t := (sum_eq_zero_iff_of_nonneg b).mp (le_antisymm e (sum_nonneg b)) r (mem_univ r)
  exact (sub_eq_zero.mp t).symm

theorem adversary_iff (h : Budget z p) :
    (∀ r, average z r ≤ value V p) ↔ Small z ∧ Anonymous z := by
  have a := loss_test h
  constructor
  · intro u
    have e := uniform_strict a.1 u
    exact ⟨a.2.mp (by rw [funext e, uniform_prob.const]),
      equalizer (fun r s => (e r).trans (e s).symm)⟩
  rintro ⟨d,t⟩ r
  have e := a.2.mpr d
  rw [show average z = (fun _ => average z r) from funext (fun s => equalizer_iff.mpr t s r),
    uniform_prob.const] at e
  exact e.le

end Rescue
