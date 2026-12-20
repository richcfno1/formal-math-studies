import Distinct

noncomputable section
namespace ExtendedBell
open Finset


def count (q m n : ℕ) := ∑ i ∈ range m, ((i+n)/q - i/q)

variable {q m n a b : ℕ}

theorem floor_inc (h : 0 < q) (a : ℕ) : (a+q)/q = a/q+1 :=
  Nat.add_div_right _ h

theorem shift_right (h : 0 < q) (m n : ℕ) : count q m (n+q) = count q m n + m := by
  have t : (∑ i ∈ range m, ((i+(n+q))/q-i/q)) =
      ∑ i ∈ range m, ((i+n)/q-i/q+1) := by
    apply sum_congr rfl
    intro i _
    rw [← add_assoc,floor_inc h]
    have v : i/q ≤ (i+n)/q := Nat.div_le_div_right (by omega)
    omega
  rw [count,count,t,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]

theorem count_full (h : 0 < q) (n : ℕ) : count q q n = n := by
  have g (k : ℕ) : count q q k = ∑ i ∈ range q, (k+i)/q := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.div_eq_of_lt (mem_range.mp hi),Nat.sub_zero,add_comm]
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [g] at ih
    rw [g]
    have t := sum_range_succ (fun i => (n+i)/q) q
    rw [sum_range_succ',ih,floor_inc h,add_zero] at t
    simp only [show ∀ i, n+1+i=n+(i+1) by intro i; omega]
    omega

theorem shift_left (h : 0 < q) (m n : ℕ) : count q (m+q) n = count q m n + n := by
  rw [add_comm m q,count,sum_range_add,← count,count_full h,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show q+i+n=i+n+q by omega,add_comm q i,floor_inc h,floor_inc h]
  omega

theorem count_lt (_h : 0 < q) (hm : m < q) (hn : n < q) :
    count q m n = m+n-q := by
  induction m with
  | zero => simp [count,Nat.sub_eq_zero_of_le hn.le]
  | succ m ih =>
    rw [count,sum_range_succ,← count,ih (by omega),Nat.div_eq_of_lt (by omega : m<q)]
    by_cases w : m+n<q
    · rw [Nat.div_eq_of_lt w]; omega
    have b : (m+n)/q = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    rw [b]
    omega

theorem count_small (h : 0 < q) (hm : m < q) (ha : a < q) (hb : b < q) :
    count q m a + count q m b ≤ count q m (a+b) := by
  rw [count_lt h hm ha,count_lt h hm hb]
  by_cases u : a+b<q
  · rw [count_lt h hm u]; omega
  rw [show a+b=a+b-q+q by omega,shift_right h,count_lt h hm (by omega)]
  omega

theorem count_super (h : 0 < q) (m a b : ℕ) :
    count q m a + count q m b ≤ count q m (a+b) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < q
    · clear ih
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        by_cases ha : a < q
        · clear ih
          induction b using Nat.strong_induction_on with
          | ind b ih =>
            by_cases hb : b < q
            · exact count_small h hm ha hb
            have t := ih (b-q) (by omega)
            rw [show b=b-q+q by omega,← add_assoc,shift_right h,shift_right h]
            omega
        have t := ih (a-q) (by omega)
        rw [show a=a-q+q by omega,show a-q+q+b=a-q+b+q by omega,shift_right h,shift_right h]
        omega
    have t := ih (m-q) (by omega)
    rw [show m=m-q+q by omega,shift_left h,shift_left h,shift_left h]
    omega

end ExtendedBell
