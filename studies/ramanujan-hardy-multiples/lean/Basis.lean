import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace DigitsRH
noncomputable section

open Nat

def S (b n : ℕ) := (digits b n).sum
def R (b n : ℕ) := ofDigits b (digits b n).reverse
def ARH (b n : ℕ) : Prop := 0<n ∧ ∃ a : ℕ, 0<a ∧ n = S b n*a + R b (S b n*a)
def MRH (b n : ℕ) : Prop := 0<n ∧ ∃ a : ℕ, 0<a ∧ n = S b n*a * R b (S b n*a)
def Niven (b n : ℕ) : Prop := 0<n ∧ S b n ∣ n

def Has (b k z n : ℕ) : Prop := ∃ j u v : ℕ, 0<u ∧ v<b^j ∧ n=v+b^j*(z+b^k*u)

def Valid (b : ℕ) (L : List ℕ) := ∀ d ∈ L, d < b

def Block (b k x y : ℕ) : Prop := ∃ L : List ℕ,
  L.length=k ∧ Valid b L ∧ ofDigits b L=x ∧ ofDigits b L.reverse=y

end
end DigitsRH
