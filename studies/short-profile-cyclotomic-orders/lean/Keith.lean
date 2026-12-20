import Orders
import Nine

noncomputable section
namespace Profile
open Polynomial Finset


/-- The quotient statements use integral polynomials. The printed first formula
    has exponent k−1 and is stated here for k≥1. At zero P 0 = 1. -/
def ConjectureOne :=
  (∀ n, ExactOrder E (P n) (n%3)) ∧
  (∀ k : ℕ, 1≤k →
    E^2∣P (3*k)-(-2:Poly)^(k-1)*(3*(1-X^3)*(Nat.choose (k+1) 2:Poly)-2)) ∧
  (∀ k : ℕ, E^2∣P (3*k+1)-E*(∑ j ∈ range (k+1), (3*(j:Poly)+1)*(-2:Poly)^j))

def ConjectureTwo :=
  (∀ n, (Q∣P n ∧ ¬Q^2∣P n) ↔ n%9=7) ∧ ∀ k, chain k

theorem conjecture_one : ConjectureOne := ⟨three_exact,printed_zero,printed_one⟩

theorem conjecture_two : ¬ConjectureTwo :=
  fun h => second_clause_false h.2

theorem first_failure : chain 0 ∧ ¬chain 1 :=
  ⟨(corrected 0).mpr (by decide),fun h => (by decide : 1%3≠0) ((corrected 1).mp h)⟩

theorem Q_order (n : ℕ) : ExactOrder Q (P n) (if n%9=7 then 1 else 0) := by
  split
  next h => simpa [ExactOrder] using (nine_exact n).mpr h
  next h => simp [ExactOrder,exclude n h]

theorem corrected_two :
    (∀ n, (Q∣P n ∧ ¬Q^2∣P n) ↔ n%9=7) ∧
    (∀ k, chain k ↔ k%3=0) :=
  ⟨nine_exact,corrected⟩

theorem parity_period (n j : ℕ) (h : 18≤n) :
    readAt (P (n+252)) j=readAt (P n) j := by
  rw [read_rows,read_rows]
  have he : index (n+252)=index n := by unfold index;split_ifs <;> omega
  unfold row
  rw [he]

theorem both_orders (n : ℕ) :
    ExactOrder E (P n) (n%3) ∧ ExactOrder Q (P n) (if n%9=7 then 1 else 0) :=
  ⟨three_exact n,Q_order n⟩

end Profile
