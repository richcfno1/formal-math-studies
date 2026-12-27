import Summability

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

def Guarantee (R w : ℕ → ℝ) (n j : ℕ) (C : ℝ) :=
  ∀ m v ε, Admissible R m n → Admissible R v n →
    0 < ε → Noise w m v n ε → errors m v n j ≤ ε*C

theorem exact_cost (hr : Caps R n) (hw : Weights w) (hj : j < n) {C : ℝ} :
    Guarantee R w n j C ↔ cost R w j ≤ C := by
  constructor
  · intro h
    obtain ⟨m,ha⟩ := realize R n
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    apply le_of_tendsto (error_limit hr ha hw hj)
    refine (ht.and (near_admissible hr ha hw)).mono (fun t ⟨hp,hv⟩ => ?_)
    rw [inv_mul_le_iff₀ hp]
    apply h m _ t (admitted hr ha (cap_box hr)) hv hp
    intro i _
    rw [move,add_sub_cancel_left,abs_of_nonneg (mul_nonneg hp.le (hw.2 i))]
  · intro h m v t hm hv ht he
    exact (simultaneous_bound hr hm hv he j hj).trans (mul_le_mul_of_nonneg_left h ht.le)

theorem optimal_vector (hr : Caps R n) (hw : Weights w) (l : ℕ → ℝ) :
    (∀ j < n, Guarantee R w n j (l j)) ↔ ∀ j < n, cost R w j ≤ l j :=
  forall_congr' fun _ => forall_congr' fun hj => exact_cost hr hw hj

theorem all_orders (hr : ∀ j, 0 < R j ∧ R j < 1) :
    (∃ C, ∀ n, ∀ j < n, Guarantee R flat n j C) ↔ Summable R := by
  rw [← bounded_iff_sum hr]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C, fun j => (exact_cost (n := j+1) (fun i _ => hr i)
      flat_weights (Nat.lt_succ_self j)).mp (h (j+1) j (Nat.lt_succ_self j))⟩
  · rintro ⟨C,h⟩
    exact ⟨C, fun _ j hj => (exact_cost (fun i _ => hr i) flat_weights hj).mpr (h j)⟩

theorem first_two (R : ℕ → ℝ) (hw : w 0 = 0) :
    cost R w 0 = w 1 ∧
    cost R w 1 = (w 2 + 2*R 0*(1+R 1)*w 1) / (1 - R 0 ^ 2) := by
  simp [cost,form,row,sum_range_succ,up,lag,hw,D,P,Q,pair,seed]
  ring

end Echo
