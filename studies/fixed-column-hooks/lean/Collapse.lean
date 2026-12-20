import Factors

noncomputable section
namespace ColumnHooks
open Finset PowerSeries

/-- A convolution on the arm/leg antidiagonal. -/
def mix (e d t : ℕ) : Series :=
  ∑ p ∈ antidiagonal t, (X : Series) ^ (e*p.1) * P p.1 * B d p.2

theorem split_U (i j : ℕ) : U (i+j) = X ^ j * U i + U j := by
  rw [U, U, U, pow_add]
  ring

theorem mix_step (d t : ℕ) :
    U (t+1) * mix (d+1) d (t+1) = mix (d+1) d t := by
  let A (p : ℕ × ℕ) := (X : Series) ^ ((d+1)*p.1) * P p.1 * B d p.2
  let F (p : ℕ × ℕ) := (X : Series) ^ p.2 * U p.1 * A p
  let G (p : ℕ × ℕ) := U p.2 * A p
  change U (t+1) * ∑ p ∈ antidiagonal (t+1), A p = ∑ p ∈ antidiagonal t, A p
  rw [Finset.mul_sum]
  have h : (∑ p ∈ antidiagonal (t+1), U (t+1) * A p) =
      ∑ p ∈ antidiagonal (t+1), (F p + G p) := by
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.mp hp, split_U, add_mul]
  have h0 : U 0 = 0 := by simp [U]
  rw [h, sum_add_distrib, Nat.sum_antidiagonal_succ (f := F),
    Nat.sum_antidiagonal_succ' (f := G),
    show F (0,t+1) = 0 by simp [F, h0], show G (t+1,0) = 0 by simp [G,h0],
    zero_add, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  simp only [F,G,A]
  rw [show (d+1)*(i+1) = (d+1)*i + (d+1) by ring, pow_add]
  rw [show (X : Series) ^ j * U (i+1) *
      (X ^ ((d+1)*i) * X ^ (d+1) * P (i+1) * B d j) =
      X ^ (d+j+1) * (X ^ ((d+1)*i) * (U (i+1) * P (i+1)) * B d j) by
        rw [show d+j+1 = j+(d+1) by omega, pow_add]
        ring, UP, mul_left_comm (U _), UB, U]
  ring

theorem mix_eval (d t : ℕ) : mix (d+1) d t = P t := by
  induction t with
  | zero => simp [mix]
  | succ t ih => apply U_cancel (j := t+1) (by omega); rw [mix_step, UP, ih]

def T (d t : ℕ) := mix d d t
@[simp] theorem T_zero (d : ℕ) : T d 0 = 1 := by simp [T,mix]

theorem T_succ (d t : ℕ) :
    T (d+1) (t+1) = P (t+1) + X ^ (d+1) * T (d+1) t := by
  rw [← mix_eval d (t+1), T, T, mix, mix, mix,
    Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ',
    B_zero, B_zero, add_assoc, add_right_inj, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only
  rw [B_step]
  ring

theorem T_expand (d t : ℕ) :
    T (d+1) t = ∑ p ∈ antidiagonal t, (X : Series) ^ ((d+1)*p.1) * P p.2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [T_succ, ih, Nat.sum_antidiagonal_succ, Finset.mul_sum]
    simp only [mul_zero, pow_zero, one_mul, add_right_inj]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_add, mul_one, pow_add]
    ring

end ColumnHooks
