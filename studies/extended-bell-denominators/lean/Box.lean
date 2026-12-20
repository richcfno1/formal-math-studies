import Floor

noncomputable section
namespace ExtendedBell
open Finset


def box (m : ℕ) := Q (Multiset.range m)

variable {m n p a b k M : ℕ}

theorem box_pos (m n : ℕ) : 0 < box m n := Q_pos _ _

theorem box_succ (m n : ℕ) :
    box (m+1) n = (m+1).ascFactorial n * box m n := by
  rw [box,Multiset.range_succ,Q_cons]
  rfl

theorem box_prod (m n : ℕ) :
    box m n = ∏ i ∈ range m, (i+1).ascFactorial n := by
  induction m with
  | zero => simp [box,Q]
  | succ m ih => rw [box_succ,ih,prod_range_succ,mul_comm]

theorem box_symm (m n : ℕ) : box m n = box n m := by
  rw [box_prod,box_prod]
  simp_rw [Nat.ascFactorial_eq_prod_range]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  omega

theorem box_zero (m : ℕ) : box m 0 = 1 := Q_zero _

theorem box_one (m : ℕ) : box m 1 = m.factorial := by
  rw [box_symm,box_prod]
  simp [Nat.one_ascFactorial]

theorem prime_layers (h : p.Prime) (u : 0 < k) (w : k ≤ M) :
    k.factorization p = ∑ i ∈ range M, if p^(i+1) ∣ k then 1 else 0 := by
  have a : k.factorization p ≤ M := by
    have b := (h.pow_dvd_iff_le_factorization u.ne').mpr (le_refl (k.factorization p))
    have q := Nat.le_of_dvd u b
    exact (Nat.lt_pow_self h.one_lt (n := k.factorization p)).le.trans (q.trans w)
  rw [sum_boole]
  have v : (range M).filter (fun i => p^(i+1) ∣ k) = range (k.factorization p) := by
    ext i
    simp only [mem_filter,mem_range,h.pow_dvd_iff_le_factorization u.ne']
    omega
  rw [v,card_range,Nat.cast_id]

theorem v_asc (h : p.Prime) (w : m+n ≤ M) :
    ((m+1).ascFactorial n).factorization p =
      ∑ i ∈ range M, ((m+n)/p^(i+1)-m/p^(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ,show m+1+n=m+n+1 by omega,
      Nat.factorization_mul (by omega) (Nat.ascFactorial_pos _ _).ne',add_apply,
      prime_layers h (by omega) (by omega),ih (by omega),← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_assoc,Nat.succ_div]
    have v : m/p^(i+1) ≤ (m+n)/p^(i+1) := Nat.div_le_div_right (by omega)
    omega

theorem layers (h : p.Prime) (w : m+n ≤ M) :
    (box m n).factorization p = ∑ i ∈ range M, count (p^(i+1)) m n := by
  rw [box_prod,Nat.factorization_prod_apply (fun i _ => (Nat.ascFactorial_pos i n).ne')]
  unfold count
  rw [sum_comm (s := range M)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact v_asc h (by omega)

theorem boxed (m a b : ℕ) : box m a * box m b ∣ box m (a+b) := by
  have u := (box_pos m a).ne'
  have v := (box_pos m b).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero u v) (box_pos _ _).ne').mp
  intro p
  by_cases h : p.Prime
  · let M := m+(a+b)
    rw [Nat.factorization_mul u v,add_apply,
      layers h (M := M) (n := a) (by unfold M; omega),
      layers h (M := M) (n := b) (by unfold M; omega),
      layers h (M := M) (by unfold M; omega),← sum_add_distrib]
    exact sum_le_sum (fun i _ => count_super (pow_pos h.pos _) _ _ _)
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

theorem boxed_left (m a b : ℕ) : box a m * box b m ∣ box (a+b) m := by
  rw [box_symm a,box_symm b,box_symm (a+b)]
  exact boxed _ _ _

end ExtendedBell
