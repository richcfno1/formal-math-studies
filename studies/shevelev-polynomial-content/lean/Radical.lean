import Arithmetic

namespace Shevelev
noncomputable section


def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem rest {p n : ℕ} (hp : p.Prime) (s : Finset ℕ) (h : s ⊆ n.primeFactors.erase p) :
    p.Coprime (∏ k ∈ s, k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Nat.coprime_mul_iff_right]
    obtain ⟨t,u⟩ := Finset.mem_erase.mp (h (Finset.mem_insert_self a s))
    exact ⟨(Nat.coprime_primes hp (Nat.mem_primeFactors.mp u).1).mpr (Ne.symm t),
      ih ((Finset.subset_insert a s).trans h)⟩

theorem quotient {p n : ℕ} (hp : p.Prime) (hn : 0<n) (e : ℕ) :
    p^(e+1) ∣ n / rad n ↔ p^(e+2) ∣ n := by
  by_cases d : p ∣ n
  · have t := (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hp,d⟩
    let z := ∏ a ∈ n.primeFactors.erase p, a
    have c := (rest hp _ (Finset.Subset.refl (n.primeFactors.erase p))).pow_left (e+1)
    have h : n = p*(z*(n / rad n)) := by
      rw [← mul_assoc,show p*z=rad n from Finset.mul_prod_erase _ (fun a => a) t]
      exact (Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)).symm
    rw [pow_succ' p (e+1),show p*p^(e+1) ∣ n ↔ p*p^(e+1) ∣ p*(z*(n/rad n)) by
      rw [← h],mul_dvd_mul_iff_left hp.ne_zero]
    exact ⟨fun l => dvd_mul_of_dvd_right l _,c.dvd_of_dvd_mul_left⟩
  have u : (n/rad n) ∣ n := Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd n)
  exact iff_of_false (fun t => d (((dvd_pow_self _ (by omega)).trans t).trans u))
    (fun t => d ((dvd_pow_self _ (by omega)).trans t))

theorem by_powers (a b : ℕ) (h : ∀ p : ℕ, p.Prime → ∀ e : ℕ, p^(e+1) ∣ a → p^(e+1) ∣ b) :
    a ∣ b := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_|e) hp
  · simp
  exact h p hp e

theorem formula {n : ℕ} (hn : 0<n) : mass (P n) = n / rad n := by
  exact Nat.dvd_antisymm (by_powers _ _ (fun p hp e =>
    ((exponent hp n e).trans (quotient hp hn e).symm).mp))
    (by_powers _ _ (fun p hp e =>
    ((exponent hp n e).trans (quotient hp hn e).symm).mpr))

end
end Shevelev
