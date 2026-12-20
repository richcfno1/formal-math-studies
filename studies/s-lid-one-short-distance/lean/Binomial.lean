import Normal
import Mathlib.Data.Nat.Choose.Basic

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

def W (k n : ℕ) : ℕ := ∑ j ∈ range (n+1), (n-j*k).choose j

theorem pad (k : ℕ) (b : n≤m) :
    W k n = ∑ j ∈ range (m+1), (n-j*k).choose j := by
  apply sum_subset (range_mono (Nat.succ_le_succ b))
  intro j _ u
  rw [mem_range] at u
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem small_W (b : n≤k) : W k n = 1 := by
  rw [W,sum_range_succ',Nat.choose_zero_right, sum_eq_zero,zero_add]
  intro i _
  rw [Nat.succ_mul]
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem pascal (h : k≤n) (j : ℕ) :
    (n+1-(j+1)*k).choose (j+1) =
    (n-(j+1)*k).choose (j+1) + (n-k-j*k).choose j := by
  rw [Nat.succ_mul]
  by_cases b : j*k+k≤n
  · rw [show n+1-(j*k+k)=(n-(j*k+k)).succ by omega,Nat.choose_succ_succ,
        show n-k-j*k=n-(j*k+k) by omega,add_comm]
  have u : 0<j := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at b;omega
  rw [Nat.choose_eq_zero_of_lt (by omega : n+1-(j*k+k)<j+1),
      Nat.choose_eq_zero_of_lt (by omega : n-(j*k+k)<j+1),
      Nat.choose_eq_zero_of_lt (by omega : n-k-j*k<j)]

theorem W_step (b : k≤n) : W k (n+1) = W k n + W k (n-k) := by
  rw [pad k (by omega : n-k≤n),pad k (by omega : n≤n+1),W,
    sum_range_succ',sum_range_succ' (fun j => (n-j*k).choose j)]
  simp_rw [pascal b,Nat.choose_zero_right]
  rw [sum_add_distrib,add_right_comm]

theorem ramp (h : n≤k) : W k (n+k) = n+1 := by
  induction n with
  | zero => rw [zero_add,small_W le_rfl]
  | succ n ih =>
    rw [Nat.succ_add,W_step (by omega),Nat.add_sub_cancel,small_W (by omega : n≤k),ih (by omega)]

def formula (k n : ℕ) : ℕ := W k (n+k) + if k≤n then W k (n-k) else 0

theorem explicit_terms (p : Source (band k 1) a) (hk : 2≤k) (n : ℕ) :
    a (n+1) = formula k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold formula
    rcases lt_trichotomy n k with h|rfl|h
    · rw [ite_eq_right (by omega),add_zero,ramp h.le,initial p (by omega) h]
    · rw [ite_eq_left le_rfl,jump p hk,ramp le_rfl,small_W (by omega : n-n≤n)]
    cases n with
    | zero => omega
    | succ n =>
      rw [recurrence p hk h,show n+1-k=n-k+1 by omega,
        ih n (by omega),ih (n-k) (by omega)]
      unfold formula
      rw [ite_eq_left (by omega : k≤n),ite_eq_left (by omega : k≤n+1),Nat.succ_add,
        W_step (by omega : k≤n+k),Nat.add_sub_cancel,Nat.sub_add_cancel (by omega : k≤n)]
      by_cases u : k≤n-k
      · rw [ite_eq_left u,W_step u]
        omega
      rw [ite_eq_right u,small_W (by omega : n-k≤k),small_W (by omega : n-k+1≤k)]
      omega

end
end Lid
