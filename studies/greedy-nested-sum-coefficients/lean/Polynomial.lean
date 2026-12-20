import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset MvPolynomial
noncomputable section
namespace Fried

abbrev Vec := ℕ →₀ ℕ

def bump (a : Vec) (i : ℕ) := a + Finsupp.single i 1

def lower (a : Vec) (i : ℕ) := a - Finsupp.single i 1

def pre (a : Vec) (j : ℕ) := ∑ i ∈ range j, a i

def shape (n m : ℕ) (a : Vec) :=
  (∀ i, n < i → a i = 0) ∧ pre a (n+1) = n+m

def slot (a : Vec) (j : ℕ) := pre a (j+1)-j

def mass (n : ℕ) (a : Vec) := ∏ j ∈ range n, slot a j

def cost (n : ℕ) (a : Vec) := ∏ i ∈ range (n+1), (a i).factorial

/-- Prefix sum with last variable X n. Numbering starts at zero. -/
def row (n : ℕ) : MvPolynomial ℕ ℕ := ∑ i ∈ range (n+1), X i

def P (n : ℕ) := ∏ i ∈ range n, row i

/-- Add m more copies of the next linear factor. -/
def C (n m : ℕ) (a : Vec) := (P n * row n ^ m).coeff a

def best (n m : ℕ) (a : Vec) := ∀ b : Vec, C n m b ≤ C n m a

variable {n m i j : ℕ} {a b : Vec}

theorem actual (n : ℕ) (a : Vec) : C n 0 a = (P n).coeff a := by simp [C]

theorem advance (n : ℕ) (a : Vec) : C (n+1) 0 a = C n 1 a := by
  simp [C,P,prod_range_succ]

theorem recurrence (n m : ℕ) (a : Vec) :
    C n (m+1) a = ∑ i ∈ range (n+1), if a i ≠ 0 then C n m (lower a i) else 0 := by
  unfold C
  rw [pow_succ,← mul_assoc,show row n=∑ i ∈ range (n+1), X i from rfl,mul_sum,coeff_sum]
  apply sum_congr rfl
  intro i _
  simp [coeff_mul_X',Finsupp.mem_support_iff,lower]

theorem pre_step (a : Vec) (i : ℕ) : pre a (i+1)=pre a i+a i := sum_range_succ .. 

theorem bumped (a : Vec) (i j : ℕ) : bump a i j = a j + if j=i then 1 else 0 := by
  simp [bump,Finsupp.single_apply]

theorem lowered (a : Vec) (i j : ℕ) : lower a i j = a j - if j=i then 1 else 0 := by
  simp [lower,Finsupp.single_apply]

theorem restore (h : a i ≠ 0) : bump (lower a i) i = a := by
  unfold bump lower
  exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))

theorem pre_bump (a : Vec) (i j : ℕ) : pre (bump a i) j = pre a j + if i<j then 1 else 0 := by
  simp only [pre,bumped,sum_add_distrib,sum_ite_eq',mem_range]

theorem slot_bump (h : 0 < slot a j) (i : ℕ) :
    slot (bump a i) j = slot a j + if i ≤ j then 1 else 0 := by
  unfold slot at *
  rw [pre_bump]
  split_ifs <;> omega

theorem slot_lower (h : a i ≠ 0) (j : ℕ) :
    slot (lower a i) j = slot a j - if i ≤ j then 1 else 0 := by
  have hh := pre_bump (lower a i) i (j+1)
  rw [restore h] at hh
  unfold slot
  split_ifs at * <;> omega

theorem cost_pos (n : ℕ) (a : Vec) : 0 < cost n a :=
  prod_pos (fun i _ => Nat.factorial_pos (a i))

theorem cost_bump (a : Vec) (hi : i ≤ n) :
    cost n (bump a i) = (a i+1) * cost n a := by
  have hm : i ∈ range (n+1) := mem_range.mpr (by omega)
  unfold cost
  rw [← mul_prod_erase _ _ hm,← mul_prod_erase (range (n+1)) (fun j => (a j).factorial) hm,
    bumped,ite_eq_left rfl,Nat.factorial_succ,mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl (by intro j hj; simp [bumped,(mem_erase.mp hj).1])

theorem shape_bump (h : shape n m a) (hi : i ≤ n) : shape n (m+1) (bump a i) := by
  obtain ⟨hz,hp⟩ := h
  constructor
  · intro j hj
    simp [bumped,hz j hj,show j ≠ i by omega]
  · rw [pre_bump,hp,ite_eq_left (by omega)]
    omega

theorem shape_lower (h : shape n (m+1) a) (hi : i ≤ n) (hp : a i ≠ 0) :
    shape n m (lower a i) := by
  obtain ⟨hz,he⟩ := h
  constructor
  · intro j hj
    simp [lowered,hz j hj]
  · have hh := pre_bump (lower a i) i (n+1)
    rw [restore hp,he,ite_eq_left (by omega)] at hh
    omega

end Fried
end
