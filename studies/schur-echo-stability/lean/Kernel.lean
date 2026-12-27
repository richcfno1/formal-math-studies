import Transfer

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

def pulse (k i : ℕ) : ℝ := if i = k+1 then 1 else 0

def K (R : ℕ → ℝ) (j k : ℕ) := cost R (pulse k) j

theorem pulse_weights (k : ℕ) : Weights (pulse k) := by
  refine ⟨by simp [pulse],fun i => ?_⟩
  unfold pulse
  split <;> norm_num

theorem resolve_lag (hw : w 0 = 0) (hi : i ≤ n) :
    ∑ k ∈ range n, pulse k i * w (k+1) = w i := by
  cases i with
  | zero => simp [pulse,hw]
  | succ i =>
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · simp [pulse]
    · intro k _ hk
      simp [pulse,Ne.symm hk]

theorem resolve_row (hw : w 0 = 0) (hj : j ≤ n) (hi : i ≤ n) (p : ℕ → ℝ) :
    ∑ k ∈ range n, row (pulse k) p j i * w (k+1) = row w p j i := by
  unfold row
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl (fun l hl => ?_)
  rw [← mul_sum,resolve_lag hw (lag_bound (by have := mem_range.mp hl; omega) hi)]

theorem kernel_action (R : ℕ → ℝ) (hw : w 0 = 0) (hj : j < n) :
    cost R w j = ∑ k ∈ range n, K R j k * w (k+1) := by
  unfold K cost form
  simp only [div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  have hl := resolve_row (n := n) (j := j) (i := i) hw hj.le
    (by have := mem_range.mp hi; omega) (Q R j)
  rw [← hl,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def aggregate (n : ℕ) (p x : ℕ → ℝ) := ∑ j ∈ range n, p j * x j

def loadings (R p : ℕ → ℝ) (n k : ℕ) := ∑ j ∈ range n, p j * K R j k

theorem adjoint (R p : ℕ → ℝ) (n : ℕ) (hw : w 0 = 0) :
    aggregate n p (cost R w) = ∑ k ∈ range n, loadings R p n k * w (k+1) := by
  unfold aggregate loadings
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  rw [← mul_sum,kernel_action R hw (mem_range.mp hj)]

theorem positive_loadings (hr : Caps R n) (hp : ∀ j < n, 0 ≤ p j) (k : ℕ) :
    0 ≤ loadings R p n k := by
  refine sum_nonneg fun j hj => mul_nonneg (hp j (mem_range.mp hj)) ?_
  exact cost_nonneg (prefix_caps hr (show j+1 ≤ n from mem_range.mp hj)) (pulse_weights k)

end Echo
