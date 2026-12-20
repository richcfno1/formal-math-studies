import Columns

open Finset
namespace PartialSums
variable {p : ℕ} {ι : Type}

def ord (p n : ℕ) := n.factorial.factorization p

theorem increasing (p : ℕ) : Monotone (ord p) := by
  intro i j h
  exact Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd
    (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero j)).mpr
      (Nat.factorial_dvd_factorial h)) p

theorem block (hp : p.Prime) (n : ℕ) {d : ℕ} (hd : d < p) :
    ord p (d+p*n) = ord p n + n := by
  induction d with
  | zero =>
    rw [zero_add]
    exact Nat.factorization_factorial_mul hp
  | succ d ih =>
    have h : ¬p ∣ d+1+p*n := by
      rw [add_comm,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hd
    rw [← ih (by omega), show d+1+p*n = (d+p*n)+1 by omega]
    unfold ord
    rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      add_apply,show (d+p*n+1).factorization p = 0 from
        Nat.factorization_eq_zero_of_not_dvd (by rwa [show d+p*n+1 = d+1+p*n by omega]),
      zero_add]

theorem desc (hp : p.Prime) (u v : ℕ) :
    ord p (u+p*v) = ord p (u/p+v) + (u/p+v) := by
  rw [← block hp (u/p+v) (Nat.mod_lt u hp.pos),mul_add,← add_assoc,Nat.mod_add_div]

theorem factorialRatio (p : ℕ) (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, ord p (f i)) + (Nat.multinomial s f).factorization p = ord p (s.sum f) := by
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.multinomial_spec s f)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (f i))
    (Nat.multinomial_pos _ _).ne', add_apply,
    Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (f i))] at h
  exact h

theorem stripping (hp : p.Prime) (s : Finset ι) (f d : ι → ℕ)
    (hd : ∀ i ∈ s, d i < p) :
    let c := s.sum d / p
    let u := s.sum f
    (Nat.multinomial s (fun i => d i + p * f i)).factorization p =
      (Nat.multinomial s f).factorization p + c + (ord p (c+u) - ord p u) := by
  dsimp only
  have h := factorialRatio p s (fun i => d i + p * f i)
  have h' := factorialRatio p s f
  have e : (∑ i ∈ s, ord p (d i+p*f i)) = ∑ i ∈ s, (ord p (f i) + f i) :=
    sum_congr rfl fun i hi => block hp _ (hd i hi)
  rw [e,sum_add_distrib,sum_add_distrib,← mul_sum,desc hp] at h
  change (∑ i ∈ s, ord p (f i)) + s.sum f + _ = ord p (s.sum d / p + s.sum f) + (s.sum d/p+s.sum f) at h
  have hl := increasing p (Nat.le_add_left (s.sum f) (s.sum d / p))
  omega

end PartialSums
