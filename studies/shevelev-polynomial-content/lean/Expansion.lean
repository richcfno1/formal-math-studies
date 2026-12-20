import Jet
import Mathlib.Data.Nat.Choose.Dvd

namespace Shevelev
noncomputable section
variable {R : Type*} [CommRing R]

theorem choose2 (k : ℕ) : 2*(k.choose 2:R)+k=(k:R)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    linear_combination ih

variable {n : ℕ} {x w g : R}

theorem Step.diag (h : Step x n w g) (k : ℕ) :
    B x n * D x (k*n) = B x n ^ k * (B x n - ((k+1).choose 2:R)*w) := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [Nat.succ_mul,D_add,h.db,← mul_assoc,ih,pow_succ,
        Nat.choose_succ_succ (k+1),Nat.choose_one_right]
    push_cast
    linear_combination (B x n)^k * ((k+1).choose 2:R) * (k+1:R) * h.ww

theorem Step.expansion (h : Step x n w g) (k : ℕ) :
    B x n ^ 2 * S x x (k*n) = B x n ^ k *
      (B x n * (k*S x x n + (k.choose 2:R)*g) + (k.choose 3:R)*w*S x x n) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [Nat.succ_mul,S_add,h.ss,h.bb,mul_add,
        ← mul_assoc (_^2) (D _ _),← mul_assoc (_^2) (S _ _ _),ih,
        sq (B x n),mul_assoc (B x n) _ (D _ _),h.diag,pow_succ,
        Nat.choose_succ_succ k 2,Nat.choose_succ_succ k 1,Nat.choose_one_right]
    push_cast
    linear_combination
      -(B x n)^k * B x n * w * S x x n * choose2 (R:=R) k +
      (B x n)^k * (k:R) * (k.choose 3:R) * S x x n * h.ww -
      (B x n)^k * B x n * (k:R)^2 * h.wg

end
end Shevelev
