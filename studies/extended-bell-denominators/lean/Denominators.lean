import Collision

noncomputable section
namespace ExtendedBell
open Finset


variable {p n a j r : ℕ} [Fact p.Prime]

theorem middle (v : 0 < a) (h : 2*a < p) (g : 0 < r) (e : n+1 = 2*(p-a)) :
    padicValRat p (entry a r n (p-a)) = 1-(r:ℤ) := by
  rw [val_entry (show a<p by omega) _ (by omega),first_touch (by omega) g,
    val_choose (by omega) (by omega) (by omega) (by omega) (by omega),
    val_once (by omega) (by omega),val_once (by omega) (by omega),val_once (by omega) (by omega)]
  ring

theorem off_center (v : 0 < a) (h : 2*a < p) (r : ℕ) (e : n+1 = 2*(p-a)) (u : j ≤ n)
    (w : j ≠ p-a) : 0 ≤ padicValRat p (entry a r n j) := by
  have t : a < p := by omega
  rw [val_entry t _ u,padicValRat.of_nat,val_once (by omega) (by omega)]
  have k := early t r (show j < 2*(p-a) by omega)
  rcases w.lt_or_gt with l|l
  · rw [val_first (by omega),val_once (by omega) (by omega)]
    omega
  rw [val_once (by omega) (by omega),val_first (by omega)]
  omega

theorem denominator_prime (v : 0 < a) (h : 2*a < p) (g : 2 ≤ r) :
    padicValRat p (rep a r (2*(p-a))) = 1-(r:ℤ) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*(p-a) ≠ 0 by omega)
  have t := middle v h (show 0 < r by omega) hn.symm
  rw [hn]
  apply Eq.trans _ t
  apply minimum _ _ (by omega)
  intro j u w
  rw [t]
  exact lt_of_lt_of_le (by omega) (off_center v h _ hn.symm u w)

theorem multiplier_necessary (v : 0 < a) (h : 2*a < p) (g : 2 ≤ r) {m : ℕ}
    (u : IntegerAt (m*rep a r (2*(p-a)))) : p^(r-1) ∣ m := by
  by_cases t : m = 0
  · rw [t]; exact dvd_zero _
  have hp : p.Prime := Fact.out
  obtain ⟨s,b⟩ := u
  have w : 0 < rep a r (2*(p-a)) := B_pos _ _
  have z := congrArg (padicValRat p) b
  rw [padicValRat.mul (by positivity) w.ne',denominator_prime v h g,padicValRat.of_nat,
    padicValRat.of_nat] at z
  rw [hp.pow_dvd_iff_le_factorization t,Nat.factorization_def _ hp]
  omega

theorem no_rescaling (v : 0 < a) (g : 2 ≤ r) (c : ℕ) (hc : 0 < c) (N : ℕ) :
    ∃ n ≥ N, ¬IntegerAt (↑(c^n) * rep a r n) := by
  obtain ⟨p,h,t⟩ := Nat.exists_infinite_primes (2*a+c+N)
  let _ : Fact p.Prime := ⟨t⟩
  refine ⟨2*(p-a),by omega,?_⟩
  intro u
  have w := multiplier_necessary v (show 2*a < p by omega) g u
  have i : p ∣ c^ (2*(p-a)) :=
    dvd_trans (by simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ r-1 by omega))) w
  have := Nat.le_of_dvd hc (t.dvd_of_dvd_pow i)
  omega

end ExtendedBell
