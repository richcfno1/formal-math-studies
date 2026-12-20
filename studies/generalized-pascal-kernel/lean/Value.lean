import Shift
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

variable (c : ℕ → R) (A B : R)

theorem E_sub (n : ℕ) (p q : R[X]) : E A B n (p-q) = E A B n p - E A B n q := by
  rw [eq_sub_iff_add_eq, ← E_add, sub_add_cancel]

theorem E_step (n : ℕ) (s : R) (p : R[X]) (h : p.natDegree ≤ n) :
    E A B (n+1) ((X+C s)*p) = (A+B*s)*E A B n p := by
  rw [add_mul,E_add,E_X,E_scale,E_low A B n p h]
  ring

theorem E_kill (n : ℕ) (p : R[X]) (h : p.natDegree ≤ n) :
    E A B (n+1) (L A B * p) = 0 := by
  rw [L,sub_mul,mul_assoc,E_sub,E_scale,E_scale,E_X,E_low A B n p h]
  ring

def prod (n : ℕ) := ∏ j ∈ range n, (A+B*c j)

theorem E_row (n : ℕ) : E A B n (P c A B n) = prod c A B n := by
  induction n with
  | zero => simp [E,prod,P,band]
  | succ n ih =>
    have h : E A B (n+1) (P c A B (n+1)) =
        E A B (n+1) ((X+C (c n))*P c A B n) := by
      cases n with
      | zero => simp [P]
      | succ n =>
        rw [P,E_sub,E_kill A B _ _ ((degreeP c A B n).trans (Nat.le_succ _)),sub_zero]
    rw [h,E_step _ _ _ _ _ (degreeP _ _ _ _),ih,prod,prod,prod_range_succ,mul_comm]

end Barry
