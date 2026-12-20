import Model

namespace Randic

open Finset
noncomputable section

/-- Parameters just above a complete hypergraph. -/
structure Window (k n r : ℕ) : Prop where
  rank : 3 ≤ k
  extra : 1 ≤ r
  width : 2*r*k ≤ n

def D (k n : ℕ) := (n-1).choose (k-1)

def count (k n r : ℕ) := n.choose k + r

variable {k n r : ℕ}

theorem Window.half (w : Window k n r) : 2*k ≤ n :=
  (Nat.mul_le_mul_right k (show 2 ≤ 2*r by have := w.extra; omega)).trans w.width

theorem Window.order (w : Window k n r) : 6 ≤ n := by
  have := w.rank
  have := w.half
  omega

theorem Window.small (w : Window k n r) : 2*r ≤ n :=
  le_trans (Nat.le_mul_of_pos_right _ (by have := w.rank; omega)) w.width

theorem rising (a b m : ℕ) (h : a ≤ b) (g : b ≤ m/2) : m.choose a ≤ m.choose b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem Window.quad (w : Window k n r) : (n-1)*(n-2) ≤ 2*D k n := by
  have := w.half
  have := w.rank
  have a := rising 2 (k-1) (n-1) (by omega) (by omega)
  have b := Nat.two_mul_choose_two (n-1)
  rw [show n-1-1=n-2 by omega] at b
  exact b.symm.le.trans (Nat.mul_le_mul_left _ a)

theorem Window.bigD (w : Window k n r) : n < D k n := by
  have := w.quad
  have := w.order
  have j : 4*(n-2) ≤ (n-1)*(n-2) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem Window.identity (w : Window k n r) : n * D k n = n.choose k * k := by
  have := w.rank
  have := w.order
  have a := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ k)] at a
  exact a

theorem Window.comparison (w : Window k n r) : 2*r*D k n ≤ n.choose k := by
  apply Nat.le_of_mul_le_mul_right _ (by have := w.rank; omega : 0 < k)
  rw [← w.identity, mul_right_comm]
  exact Nat.mul_le_mul_right _ w.width

theorem Window.many (w : Window k n r) : 3 ≤ count k n r := by
  have a := w.comparison
  have b := w.extra
  have c := w.bigD
  have d := Nat.le_mul_of_pos_right (2*r) (show 0 < D k n by omega)
  unfold count
  omega

theorem Window.between (w : Window k n r) :
    n.choose k < count k n r ∧ count k n r < (n+1).choose k := by
  have := w.extra
  have := w.rank
  have := w.small
  have j : D k n ≤ n.choose (k-1) := Nat.choose_le_choose _ (by omega)
  have := w.bigD
  have a := Nat.choose_succ_succ n (k-1)
  rw [Nat.succ_eq_add_one (k-1), Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.succ_eq_add_one n] at a
  unfold count
  omega

end
end Randic
