import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Trail
noncomputable section
open Nat

def Z (b n : ℕ) := multiplicity b n.factorial
def loss (b p : ℕ) := (p-1)*b.factorization p
def L (b : ℕ) := b.primeFactors.sup (loss b)
def σ (p n : ℕ) := (p.digits n).sum
def trunc (b k : ℕ) := (b^k-1)/L b
def α (b k : ℕ) := trunc b k - Z b (b^k)
def len (b n : ℕ) := (b.digits n).length
def η (b k : ℕ) := len b (α b k)
def digit (b n i : ℕ) := (n/b^i)%b
def unequal (b k : ℕ) := (Finset.range k).filter fun i =>
  digit b (trunc b k) i ≠ digit b (Z b (b^k)) i

variable {b p n t : ℕ}

theorem divisor (hb : 1<b) : t ≤ Z b n ↔ b^t ∣ n.factorial :=
  (pow_dvd_iff_le_multiplicity hb.ne' (factorial_ne_zero _)).symm

theorem maximal (hb : 1<b) : ∃ p ∈ b.primeFactors, L b = loss b p := by
  obtain ⟨p,hp,hd⟩ := exists_prime_and_dvd hb.ne'
  exact Finset.exists_mem_eq_sup _ ⟨p,mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩ _

theorem bounded (h : p ∈ b.primeFactors) : loss b p ≤ L b := Finset.le_sup h

theorem loss_pos (h : p ∈ b.primeFactors) : 0<loss b p := by
  obtain ⟨hp,hd,hb⟩ := mem_primeFactors.mp h
  exact Nat.mul_pos (by have := hp.two_le;omega) (hp.factorization_pos_of_dvd hb hd)

theorem positive (hb : 1<b) : 0<L b := by
  obtain ⟨p,hp,e⟩ := maximal hb
  rw [e]
  exact loss_pos hp

theorem Llt (hb : 1<b) : L b < b := by
  obtain ⟨p,hp,e⟩ := maximal hb
  obtain ⟨h,d,t⟩ := mem_primeFactors.mp hp
  rw [e,loss]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by have := h.two_le;omega)
    (h.factorization_pos_of_dvd t d)) Nat.mul_factorization_le

theorem listBound (hb : 1<b) (a : List ℕ) :
    a.sum ≤ ofDigits b a ∧ (a.sum=0 → ofDigits b a=0) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.sum_cons,ofDigits_cons]
    constructor
    · exact Nat.add_le_add_left (ih.1.trans (Nat.le_mul_of_pos_left _ (by omega))) _
    · intro e
      rw [ih.2 (by omega),mul_zero,add_zero]
      omega

theorem σ_le (hp : 1<p) : σ p n ≤ n := by
  unfold σ
  simpa only [ofDigits_digits] using (listBound hp (p.digits n)).1

theorem σ_pos (hp : 1<p) (hn : 0<n) : 0<σ p n := by
  by_contra! h
  have e := (listBound hp (p.digits n)).2 (Nat.eq_zero_of_le_zero h)
  rw [ofDigits_digits] at e
  omega

theorem legendre (hp : p.Prime) :
    (p-1)*n.factorial.factorization p + σ p n = n := by
  rw [sub_one_mul_factorization_factorial hp]
  exact Nat.sub_add_cancel (σ_le hp.one_lt)

end
end Trail
