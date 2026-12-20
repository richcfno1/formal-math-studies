import Todd

noncomputable section
namespace ExtendedBell
open Finset


variable {p n m a j r : ℕ} [Fact p.Prime]

theorem val_first (h : n < p) : padicValRat p (n.factorial:ℚ) = 0 := by
  have t := multiplicity_factorial_mul_add 0 h
  have u : multiplicity p 1 = 0 := by
    rw [← Nat.factorization_def _ (Fact.out : p.Prime),Nat.factorization_one]
    rfl
  rw [padicValRat.of_nat]
  simpa [u] using congrArg (fun x : ℕ => (x:ℤ)) t

theorem val_once (h : p ≤ n) (u : n < 2*p) : padicValRat p (n.factorial:ℚ) = 1 := by
  have t := multiplicity_factorial_mul_add (p := p) 1 (n := n-p) (by omega)
  rw [mul_one,Nat.add_sub_of_le h] at t
  have v := multiplicity_factorial_mul (p := p) 1
  have a := val_first (p := p) (n := 1) (Fact.out : p.Prime).one_lt
  rw [padicValRat.of_nat] at a
  rw [mul_one] at v
  rw [padicValRat.of_nat,t,v]
  omega

theorem val_choose (h : p ≤ n) (k : n < 2*p) (u : j ≤ n)
    (a : j < p) (b : n-j < p) :
    padicValRat p (n.choose j:ℚ) = 1 := by
  have q : (n.choose j:ℚ)*j.factorial*(n-j).factorial = (n.factorial:ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial u
  have f := Nat.factorial_pos j
  have g := Nat.factorial_pos (n-j)
  have z := Nat.choose_pos u
  have t := val_once h k
  rw [← q,padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),val_first a,val_first b,add_zero,add_zero] at t
  exact t

theorem Q_pow (a r n : ℕ) :
    Q (Multiset.replicate r a) n = ((a+1).ascFactorial n)^r := by simp [Q]

theorem val_weight (h : a < p) (r n : ℕ) :
    padicValRat p (Q (Multiset.replicate r a) n:ℚ) =
      (r:ℤ)*padicValRat p ((a+n).factorial:ℚ) := by
  have t : (a.factorial:ℚ) * (a+1).ascFactorial n = ((a+n).factorial:ℚ) :=
    by exact_mod_cast Nat.factorial_mul_ascFactorial _ _
  have f := Nat.factorial_pos a
  have g := Nat.ascFactorial_pos a n
  rw [Q_pow,Nat.cast_pow,padicValRat.pow,← t,padicValRat.mul
    (by positivity) (by positivity),val_first h,zero_add]

def rep (a r : ℕ) := B (Multiset.replicate r a)
def entry (a r n j : ℕ) : ℚ :=
  (n.choose j:ℚ) * ker (Multiset.replicate r a) j (n-j+1) * rep a r j

theorem entry_pos (a r : ℕ) (h : j ≤ n) : 0 < entry a r n j := by
  unfold entry rep
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos h) (ker_pos _ _ _)) (B_pos _ _)

theorem rep_sum (a r n : ℕ) :
    rep a r (n+1) = ∑ j ∈ range (n+1), entry a r n j :=
  recursion _ _

theorem val_entry (h : a < p) (r : ℕ) (u : j ≤ n) :
    padicValRat p (entry a r n j) =
      padicValRat p (n.choose j:ℚ) + (r:ℤ) *
        (padicValRat p ((a+(n+1)).factorial:ℚ) -
          (padicValRat p ((a+j).factorial:ℚ) + padicValRat p ((a+(n-j+1)).factorial:ℚ))) +
      padicValRat p (rep a r j) := by
  have t : 0 < rep a r j := B_pos _ _
  have z := Nat.choose_pos u
  have w : 0 < ker (Multiset.replicate r a) j (n-j+1) := ker_pos _ _ _
  have := Q_pos (Multiset.replicate r a) j
  have := Q_pos (Multiset.replicate r a) (n-j+1)
  have := Q_pos (Multiset.replicate r a) (n+1)
  rw [entry,padicValRat.mul (by positivity) t.ne',padicValRat.mul (by positivity) w.ne',
    ker,show j+(n-j+1)=n+1 by omega,padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),val_weight h,val_weight h,val_weight h]
  ring

end ExtendedBell
