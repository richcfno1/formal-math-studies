import Model
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

namespace Balance

open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {w : Word d}

theorem num_cat (w : Word d) (x : Fin d) (i n m : ℕ) :
    num w x i (n+m) = num w x i n + num w x (i+n) m := by
  induction m with
  | zero => simp [num]
  | succ m ih =>
    rw [← Nat.add_assoc, num, ih]
    simp only [num,Nat.add_assoc]

theorem num_head (w : Word d) (x : Fin d) (i n : ℕ) :
    num w x i (n+1) = (if w i = x then 1 else 0) + num w x (i+1) n := by
  rw [Nat.add_comm n 1,num_cat]
  simp [num]

theorem num_hit (w : Word d) (x : Fin d) (i n : ℕ) :
    0 < num w x i n ↔ ∃ j < n, w (i+j) = x := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num]
    by_cases e : w (i+n) = x
    · exact iff_of_true (by simp [e]) ⟨n,by omega,e⟩
    rw [ite_eq_right e,Nat.add_zero,ih]
    constructor
    · rintro ⟨j,hj,r⟩
      exact ⟨j,by omega,r⟩
    · rintro ⟨j,hj,r⟩
      exact ⟨j,by by_contra! f; rw [show j=n by omega] at r; contradiction,r⟩

theorem num_mono (w : Word d) (x : Fin d) (i : ℕ) {n m : ℕ} (e : n ≤ m) :
    num w x i n ≤ num w x i m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [num_cat]
  omega

theorem multiply_bounds (x : Fin d) {q a b : ℕ}
    (h : ∀ i, a ≤ num w x i q ∧ num w x i q ≤ b) (i n : ℕ) :
    n*a ≤ num w x i (n*q) ∧ num w x i (n*q) ≤ n*b := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,num_cat]
    have := h (i+n*q)
    omega

theorem compare_total (x : Fin d) {q a b L : ℕ}
    (h : ∀ i, a ≤ num w x i q ∧ num w x i q ≤ b) (div : q ∣ L) :
    L*a ≤ q*num w x 0 L ∧ q*num w x 0 L ≤ L*b := by
  obtain ⟨k,rfl⟩ := div
  rw [Nat.mul_comm q k]
  have e := multiply_bounds x h 0 k
  constructor
  · exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left q e.1)
  · exact le_trans (Nat.mul_le_mul_left q e.2) (by ring_nf; exact le_rfl)

def FixedCounts (w : Word d) (x : Fin d) (i q : ℕ) :=
  ∀ j, num w x (i+j*q) q = num w x i q

/-- Missing one residue makes low and high aligned counts put restrictions
on windows shorter and longer by one. -/
theorem tight (bal : Balanced w) (x : Fin d) {i q : ℕ} (pos : 2 ≤ q)
    (gap : ∀ j, w (i+j*q) ≠ x) (bad : ¬FixedCounts w x i q)
    {L : ℕ} (lo : q-1 ∣ L) (hi : q+1 ∣ L) :
    ∃ k, L*k + num w x 0 L ≤ q*num w x 0 L ∧
      q*num w x 0 L + num w x 0 L ≤ L*(k+1) := by
  unfold FixedCounts at bad
  push Not at bad
  obtain ⟨j,hj⟩ := bad
  have pair : ∃ a b k, num w x (i+a*q) q = k+1 ∧ num w x (i+b*q) q = k := by
    have e := bal x (i+j*q) i q
    have f := bal x i (i+j*q) q
    rcases lt_or_gt_of_ne hj with z|z
    · exact ⟨0,j,_,by simp; omega,rfl⟩
    · exact ⟨j,0,_,by simp; omega,rfl⟩
  obtain ⟨a,b,k,A,B⟩ := pair
  have high : num w x (i+a*q+1) (q-1) = k+1 := by
    have e := num_head w x (i+a*q) (q-1)
    rw [Nat.sub_add_cancel (by omega),ite_eq_right (gap a)] at e
    omega
  have low : num w x (i+b*q) (q+1) = k := by
    rw [num, B, Nat.add_assoc i,← Nat.succ_mul,ite_eq_right (gap (b+1))]
    omega
  have bounds (n : ℕ) (e : q-1 ≤ n) (f : n ≤ q+1) (s : ℕ) :
      k ≤ num w x s n ∧ num w x s n ≤ k+1 := by
    have := bal x (i+a*q+1) s (q-1)
    have := bal x s (i+b*q) (q+1)
    have := num_mono w x s e
    have := num_mono w x s f
    omega
  have left := (compare_total x (bounds (q-1) le_rfl (by omega)) lo).1
  have right := (compare_total x (bounds (q+1) (by omega) le_rfl) hi).2
  refine ⟨k,?_,by linarith⟩
  have e := congrArg (· * num w x 0 L) (Nat.sub_add_cancel (show 1 ≤ q by omega))
  linarith

end
end Balance
