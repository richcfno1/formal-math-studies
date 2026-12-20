import Shift

namespace CF
open Finset

def bin (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)
def term (n k : ℕ) := bin n k * k.fastFib * (bin (2*(n-k)) (n-k) / (n-k+1))

def acc (n : ℕ) : ℕ → ℕ
 | 0 => 0
 | j+1 => acc n j + term n j

def quick (n : ℕ) := acc n (n+1)

theorem sum_acc (n j : ℕ) : acc n j = ∑ k ∈ range j, term n k := by
  induction j with
  | zero => simp [acc]
  | succ j h => rw [acc,sum_range_succ,h]

theorem quick_eq (n : ℕ) : quick n = a n := by
  rw [quick,sum_acc,a]
  apply sum_congr rfl
  intro k h
  have l := Nat.le_of_lt_succ (mem_range.mp h)
  rw [term,Nat.fastFib_eq,catalan_eq_centralBinom_div,Nat.centralBinom,
    Nat.choose_eq_factorial_div_factorial l,
    Nat.choose_eq_factorial_div_factorial (show n-k ≤ 2*(n-k) by omega),
    show 2*(n-k)-(n-k) = n-k by omega]
  unfold bin
  rw [show 2*(n-k)-(n-k) = n-k by omega]

def Check (n : ℕ) : Bool :=
  decide (quick (n+1)^2 < quick n * quick (n+2) ∧
    (n+1) * (quick n * quick (n+2)) < (n+2) * quick (n+1)^2)

set_option maxHeartbeats 3000000 in
theorem checked : (List.range 35).all (fun i => Check (i+1)) = true := by
  decide +kernel

theorem prefix_case (n : ℕ) (hl : 1 ≤ n) (hu : n < 36) :
    a (n+1)^2 < a n * a (n+2) ∧ (n+1) * (a n * a (n+2)) < (n+2) * a (n+1)^2 := by
  have h := List.all_eq_true.mp checked (n-1) (List.mem_range.mpr (by omega))
  simp only [Check,Nat.sub_add_cancel hl,decide_eq_true_eq,quick_eq] at h
  exact h

end CF
