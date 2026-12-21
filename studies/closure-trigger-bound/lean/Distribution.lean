import Pairs
import Totals
import Iso

/-! # Allocation of the weighted boundary to individual coordinates -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

variable {a : Finset α → ℝ}

def allocated (C : Finset α → Finset α) (a : Finset α → ℝ) (j : α) : ℝ :=
  ∑ s : Finset α, mass C a s * pay C s j

def markedMass (C : Finset α → Finset α) (a : Finset α → ℝ) (j : α) : ℝ :=
  ∑ s : Finset α, mass C a s * bit (flags C s) j

def variation (C : Finset α → Finset α) (a : Finset α → ℝ) (i : α) : ℝ :=
  ∑ s : Finset α, if i ∈ s then mass C a (s.erase i) - mass C a s else 0

theorem toll_le_allocated (h : ClosedMap C) (ha : Decreasing a) (j : α) :
    ∑ s ∈ event C j, mass C a s * toll (pv (event C j) s).card ≤ allocated C a j := by
  let z (s : Finset α) := mass C a s * bit (flags C s) j
  have hz : ∑ t ∈ (univ.erase j).powerset, z t =
      ∑ t ∈ (univ.erase j).powerset, z (insert j t) := by
    have hh := balanced h a j
    rw [split_cube j, sum_add_distrib, event, sum_filter] at hh
    have hr : ∑ t ∈ (univ.erase j).powerset, z t =
        ∑ t ∈ (univ.erase j).powerset, if j ∈ C t then mass C a t else 0 := by
      apply sum_congr rfl
      intro t ht
      have hn := (subset_erase.mp (mem_powerset.mp ht)).2
      simp [z, bit, flag_zero h hn]
    rw [← hr] at hh
    change (∑ t ∈ (univ.erase j).powerset, z t) +
      (∑ t ∈ (univ.erase j).powerset, z (insert j t)) = _ at hh
    linarith
  have hp := sum_le_sum (s := (univ.erase j).powerset) (fun t ht => pair_cost h ha j ht)
  simp only [sum_add_distrib, ← mul_sum] at hp
  unfold z at hz
  rw [hz] at hp
  unfold allocated
  rw [event, sum_filter, split_cube j, sum_add_distrib]
  exact le_of_add_le_add_right hp

theorem allocation_bound (h : ClosedMap C) (ha : Decreasing a) (j : α) :
    2 * (((univ.erase j).powerset.card : ℝ) - (event C j).card) * markedMass C a j ≤
      ((univ.erase j).powerset.card : ℝ) * allocated C a j := by
  have hu : ∀ s ∈ event C j, ∀ t ∈ (univ.erase j).powerset, s ⊆ t → t ∈ event C j := by
    intro s hs t ht hst
    exact mem_filter.mpr ⟨ht, h.2.1 s t hst (mem_filter.mp hs).2⟩
  have hi := iso (univ.erase j) (event C j) (mass C a) (filter_subset _ _) hu
    (mass_nn C ha) (mass_anti h ha)
  have hg := hi.trans (mul_le_mul_of_nonneg_left (toll_le_allocated h ha j) (Nat.cast_nonneg _))
  rw [markedMass, balanced h a]
  linarith only [hg]

theorem total_allocation (h : ClosedMap C) (ha : Decreasing a) :
    ∑ j : α, allocated C a j ≤ ∑ i : α, variation C a i := by
  unfold allocated variation
  rw [sum_comm, sum_comm (s := (univ : Finset α))]
  refine sum_le_sum fun s _ => ?_
  simp only [pay, mul_sum]
  rw [sum_comm, ← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_le_sum fun i _ => mass_budget h ha s i

theorem deficit_bound (h : ClosedMap C) (ha : Decreasing a) :
    (∑ x ∈ rows C, a x * (2 * (x.card : ℝ) - (Fintype.card α : ℝ))) ≤
      ∑ j : α, (markedMass C a j - allocated C a j) := by
  rw [total_deficit h a, sum_sub_distrib, sum_sub_distrib]
  exact sub_le_sub_left (total_allocation h ha) _

end
end Trigger
