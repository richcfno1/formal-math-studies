import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic

namespace Reversal

/-- No two adjacent equally long nonempty blocks coincide. -/
def SquareFree (u : ℕ → Fin 3) : Prop :=
  ∀ i q : ℕ, 0 < q → (∀ j < q, u (i+j) = u (i+q+j)) → False

def bit (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i % 2 = 0 then bit (i/2) else 1 - bit (i/2)
termination_by i
decreasing_by all_goals omega

theorem bit_le (i : ℕ) : bit i ≤ 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [bit]
    split
    · decide
    split
    · exact ih _ (by omega)
    omega

theorem even_bit (i : ℕ) : bit (2*i) = bit i := by
  by_cases h : i = 0
  · simp [h]
  rw [bit,ite_eq_right (by omega),ite_eq_left (by omega),show 2*i/2=i by omega]

theorem odd_bit (i : ℕ) : bit (2*i+1) = 1 - bit i := by
  rw [bit,ite_eq_right (by omega),ite_eq_right (by omega),show (2*i+1)/2=i by omega]

theorem even_pair (i : ℕ) (h : i%2 = 0) : bit i ≠ bit (i+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, i=2*m := ⟨i/2,by omega⟩
  rw [even_bit,odd_bit]
  have := bit_le m
  omega

theorem no_overlap (i p : ℕ) (hp : 0 < p)
    (h : ∀ j ≤ p, bit (i+j) = bit (i+p+j)) : False := by
  induction p using Nat.strong_induction_on generalizing i with
  | ind p ih =>
    by_cases e : p%2 = 0
    · obtain ⟨q,rfl⟩ : ∃ q, p=2*q := ⟨p/2,by omega⟩
      apply ih q (by omega) (i/2) (by omega)
      intro j hj
      have t := h (2*j) (by omega)
      by_cases k : i%2 = 0
      · rw [show i+2*j=2*(i/2+j) by omega,show i+2*q+2*j=2*(i/2+q+j) by omega,
            even_bit,even_bit] at t
        exact t
      rw [show i+2*j=2*(i/2+j)+1 by omega,show i+2*q+2*j=2*(i/2+q+j)+1 by omega,
          odd_bit,odd_bit] at t
      have := bit_le (i/2+j)
      have := bit_le (i/2+q+j)
      omega
    have alt (j : ℕ) (hj : j < p) : bit (i+j) ≠ bit (i+(j+1)) := by
      by_cases k : (i+j)%2 = 0
      · exact even_pair (i+j) k
      rw [h j (by omega),h (j+1) (by omega)]
      exact even_pair _ (by omega)
    have loop (j : ℕ) (hj : j ≤ p) :
        if j%2 = 0 then bit (i+j) = bit i else bit (i+j) ≠ bit i := by
      induction j with
      | zero => simp
      | succ j s =>
        have a := alt j hj
        have b := bit_le (i+j)
        have c := bit_le (i+(j+1))
        have d := bit_le i
        specialize s (by omega)
        split at s <;> split <;> omega
    have bad := loop p le_rfl
    rw [ite_eq_right e] at bad
    exact bad (h 0 (by omega)).symm

/-- Encode the adjacent differences of the binary sequence. -/
def ternary (i : ℕ) : Fin 3 := ⟨1 + bit (i+1) - bit i,by have := bit_le (i+1); omega⟩

theorem source : SquareFree ternary := by
  intro i q hq h
  have shift (j : ℕ) (hj : j ≤ q) :
      bit (i+q+j) + bit i = bit (i+j) + bit (i+q) := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      specialize ih (by omega)
      have eq := congrArg Fin.val (h j hj)
      simp only [ternary,Nat.add_assoc] at eq
      have := bit_le (i+j)
      have := bit_le (i+(q+j))
      rw [Nat.add_assoc] at ih ⊢
      omega
  have t := shift q le_rfl
  have := bit_le (i+q+q)
  have := bit_le i
  apply no_overlap i q hq
  intro j hj
  have := shift j hj
  omega

end Reversal
