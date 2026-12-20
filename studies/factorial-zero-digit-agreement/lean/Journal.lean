import Limit
namespace Trail
noncomputable section
open Nat Filter
open scoped Topology

/-- Largest natural strictly below the scaled limit.  At exact integers
the journal uses the expansion with a tail of maximal digits. -/
def first (b k : ℕ) := ⌈θ b*(b:ℝ)^k⌉₊-1

/-- The digit at fractional position j, where j starts at one. -/
def fractional (b j : ℕ) := first b j % b

/-- Count by positions from the right, comparing the corresponding
fractional digit of the infinite expansion at each position. -/
def disagreements (b k : ℕ) := (Finset.range k).filter (fun i =>
    fractional b (k-i) ≠ digit b (Z b (b^k)) i)

variable {b k : ℕ}

theorem first_eq (hb : 1<b) (k : ℕ) : first b k = trunc b k := by
  have l : (0:ℝ)<L b := by exact_mod_cast positive hb
  have h₁ : (L b:ℝ)*trunc b k < (b:ℝ)^k := by exact_mod_cast trunc_lt hb k
  have hn : b^k ≤ L b*(trunc b k+1) := le_of_not_gt fun h =>
    (Nat.not_succ_le_self _) ((trunc_max hb).mpr h)
  have h₂ : (b:ℝ)^k ≤ (L b:ℝ)*((trunc b k:ℝ)+1) := by exact_mod_cast hn
  have eq : ⌈θ b*(b:ℝ)^k⌉₊=trunc b k+1 := by
    rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,θ]
    constructor <;> field_simp <;> linarith
  rw [first,eq,Nat.add_sub_cancel]

theorem position (hb : 1<b) (k i : ℕ) :
    fractional b (k-i) = digit b (trunc b k) i := by
  rw [fractional,first_eq hb,digit,remove hb]

theorem count_eq (hb : 1<b) (k : ℕ) : disagreements b k = unequal b k := by
  simp only [disagreements,unequal,position hb]

theorem blocks (hb : 1<b) (n : ℕ) : b^n ∣ (b*n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact dvd_trans (Nat.mul_dvd_mul ih (dvd_factorial (by omega) le_rfl))
      (factorial_mul_factorial_dvd_factorial_add _ _)

theorem full_length (hb : 1<b) (hk : 0<k) :
    len b (Z b (b^k))=k ∧ len b (first b k)=k := by
  have h : b^(k-1) ≤ Z b (b^k) := by
    rw [divisor hb]
    have factor : b^k=b*b^(k-1) := by rw [←pow_succ',Nat.succ_eq_add_one,show k-1+1=k by omega]
    rw [factor]
    exact blocks hb _
  have u : trunc b k < b^k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (positive hb)) (trunc_lt hb k)
  rw [first_eq hb]
  have a := upper hb k
  have low := (lt_digits_length_iff hb _).mpr h
  have high := (digits_length_le_iff hb _).mpr u
  have e := le_length_digits_le b _ _ a
  unfold len
  omega

theorem journal23 (hb : 1<b) (hk : 0<k) :
    Tendsto (fun n : ℕ => (Z b n:ℝ)/n) atTop (𝓝 (θ b)) ∧
    len b (Z b (b^k))=k ∧ len b (first b k)=k ∧
    (disagreements b k).card ≤ len b k + 1 := by
  rw [count_eq hb]
  exact ⟨limit hb,(full_length hb hk).1,(full_length hb hk).2,conjecture23 hb hk⟩

end
end Trail
