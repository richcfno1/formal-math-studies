import Counts

noncomputable section
namespace Up
open Polynomial Finset

def index (r d : ℕ) := (2^(r+d)) ||| (2^r-1 : ℕ)

theorem bit (r d i : ℕ) : (index r d).testBit i = true ↔ i < r ∨ i+1 = r+d+1 := by
  rw [index,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  simp
  omega

theorem size (r d : ℕ) : 2^(r+d) ≤ index r d ∧ index r d < 2^(r+d+1) := by
  constructor
  · apply Nat.le_of_testBit
    intro i hi
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hi
    exact (bit r d i).mpr (Or.inr (by omega))
  · apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · have h : 2^r < 2^(r+d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt (Nat.sub_le _ _) h

theorem holes (r d : ℕ) : TwoZeros (index r d) ↔ 2 ≤ d := by
  simp only [TwoZeros, ← Bool.not_eq_true,bit]
  constructor
  · rintro ⟨i,j,t,a,b,c,e,f⟩
    omega
  intro h
  exact ⟨r,r+1,r+d,by omega,by omega,by omega,by omega,by omega⟩

theorem count_index {r d n : ℕ} (hn : r+d+1 < n) :
    (perms (range n) (fun i => (index r d).testBit i = true)).card +
      (n-1).choose r = n.choose (r+d+1) * (r+d).choose r := by
  simpa only [card_range,Nat.add_sub_cancel,bit] using
    (one_gap (r := r) (m := r+d+1) (S := range n) (by omega) (by simpa using hn))

def strip (r : ℕ) : ℝ[X] := ∏ i ∈ range r, (X - C ((i : ℝ)+1))
def tail (r d : ℕ) : ℝ[X] := ∏ i ∈ range d, (X - C ((r : ℝ)+1+i))
def height (r d : ℕ) : ℝ := ((r : ℝ)+d+1)*d.factorial
def core (r d : ℕ) : ℝ[X] := X * tail r d - C (height r d)
def poly (r d : ℕ) : ℝ[X] :=
  C (1 / ((r.factorial : ℝ) * height r d)) * strip r * core r d

theorem height_pos (r d : ℕ) : 0 < height r d := by
  unfold height
  have h := Nat.factorial_pos d
  positivity

theorem falling {m n : ℕ} (h : m ≤ n) :
    ∏ i ∈ range m, ((n : ℝ)-i) = (m.factorial : ℝ) * n.choose m := by
  rw [← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,ih (by omega),Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega), mul_comm]

theorem strip_eval {n r : ℕ} (hn : r < n) :
    (strip r).eval (n : ℝ) = (r.factorial : ℝ) * (n-1).choose r := by
  rw [← falling (by omega), Nat.cast_sub (by omega),Nat.cast_one,strip,eval_prod]
  apply prod_congr rfl
  intro i _
  rw [eval_sub,eval_X,eval_C]
  ring

theorem product_eval {n r d : ℕ} (hn : r+d+1 < n) :
    (strip r * (X * tail r d)).eval (n : ℝ) =
      ((r+d+1).factorial : ℝ) * n.choose (r+d+1) := by
  rw [← falling hn.le, prod_range_succ',prod_range_add]
  simp only [strip,tail, eval_mul,eval_X,eval_prod,eval_sub,eval_C,Nat.cast_add,
    Nat.cast_zero,Nat.cast_one,sub_zero]
  simp_rw [show ∀ i : ℕ, (r : ℝ)+i+1=r+1+i from fun i => by ring]
  ring
end Up
