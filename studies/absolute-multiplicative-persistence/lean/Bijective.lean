import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lamont

/-- Bijective digits, low to high. The empty word denotes zero.
Base zero is an unused dummy value. -/
def digits (b n : ℕ) : List ℕ :=
  if 0 < b ∧ 0 < n then
    ((n-1) % b + 1) :: digits b ((n-1)/b)
  else []
termination_by n
decreasing_by exact lt_of_le_of_lt (Nat.div_le_self ..) (by omega)

def value (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: l => value b l * b + d

def product (b n : ℕ) := (digits b n).prod

variable {b n q r : ℕ}

theorem split (hb : 0 < b) (hn : 0 < n) :
    ∃ u v, 0 < v ∧ v ≤ b ∧ n = u*b+v := by
  refine ⟨(n-1)/b, (n-1)%b+1, by omega, Nat.mod_lt _ hb, ?_⟩
  have := Nat.div_add_mod (n-1) b
  rw [Nat.mul_comm] at this
  omega

theorem digits_step (hr : 0 < r) (hle : r ≤ b) :
    digits b (q*b+r) = r :: digits b q := by
  have hd : (q*b+r-1)/b=q := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; simp; omega)
  have hm := Nat.div_add_mod (q*b+r-1) b
  rw [hd,Nat.mul_comm] at hm
  have he : (q*b+r-1)%b + 1 = r := by omega
  rw [digits, ite_eq_left ⟨by omega,by omega⟩, hd, he]

theorem correct (hb : 0 < b) (n : ℕ) :
    value b (digits b n) = n ∧ ∀ d ∈ digits b n, 0 < d ∧ d ≤ b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,digits,value]
    obtain ⟨q,r,hr,hle,rfl⟩ := split hb (Nat.pos_of_ne_zero hn)
    obtain ⟨he,hd⟩ := ih q (by nlinarith)
    simp [digits_step hr hle,value,he,hr,hle]
    exact hd

theorem unique (_hb : 0 < b) (l : List ℕ) (h : ∀ d ∈ l, 0 < d ∧ d ≤ b) :
    digits b (value b l) = l := by
  induction l with
  | nil => simp [value,digits]
  | cons d l ih =>
    simp only [List.forall_mem_cons] at h
    rw [value,digits_step h.1.1 h.1.2,ih h.2]

theorem product_step (hr : 0 < r) (hle : r ≤ b) :
    product b (q*b+r) = product b q * r := by
  simp only [product,digits_step hr hle,List.prod_cons,Nat.mul_comm r]

theorem product_small (hn : 0 < n) (hle : n ≤ b) : product b n = n := by
  simpa [product,show digits b 0=[] by simp [digits]] using
    (product_step (q:=0) hn hle)

theorem product_pos (hb : 0 < b) (n : ℕ) : 0 < product b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,product,digits]
    obtain ⟨q,r,hr,hle,rfl⟩ := split hb (Nat.pos_of_ne_zero hn)
    rw [product_step hr hle]
    exact Nat.mul_pos (ih q (by nlinarith)) hr

theorem product_drop (hb : 0 < b) (hn : b < n) : product b n + b ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨q,r,hr,hle,rfl⟩ := split hb (lt_trans hb hn)
    have hq : 0 < q := by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at hn; omega
    rw [product_step hr hle]
    have hprod : product b q ≤ q := by
      by_cases h : q ≤ b
      · exact (product_small hq h).le
      · exact le_trans (Nat.le_add_right ..) (ih q (by nlinarith) (by omega))
    nlinarith [Nat.mul_le_mul_right r hprod]

end Lamont
