import Basis
namespace Trail
noncomputable section
open Nat
variable {b p n t k : ℕ}

theorem criterion (hb : 1<b) : t ≤ Z b n ↔
    ∀ p ∈ b.primeFactors, loss b p*t+σ p n ≤ n := by
  rw [divisor hb,←factorization_prime_le_iff_dvd (by positivity) (factorial_ne_zero _)]
  have term (p : ℕ) (hp : p.Prime) :
      (b^t).factorization p ≤ n.factorial.factorization p ↔ loss b p*t+σ p n ≤ n := by
    rw [factorization_pow,smul_apply,smul_eq_mul,loss,
      mul_comm t,←mul_le_mul_iff_right₀ (show 0<p-1 by have := hp.two_le;omega),
      ←mul_assoc,←Nat.add_le_add_iff_right (n:=σ p n),legendre hp]
  constructor
  · intro h p hmem
    have hp := (mem_primeFactors.mp hmem).1
    exact (term p hp).mp (h p hp)
  · intro h p hp
    by_cases d : p ∣ b
    · exact (term p hp).mpr (h p (mem_primeFactors.mpr ⟨hp,d,by omega⟩))
    · simp [factorization_pow,factorization_eq_zero_of_not_dvd d]

theorem ceiling (hb : 1<b) (hn : 0<n) : L b * Z b n < n := by
  obtain ⟨p,hp,e⟩ := maximal hb
  have a := (criterion hb).mp (le_refl (Z b n)) p hp
  have u := σ_pos (mem_primeFactors.mp hp).1.one_lt hn
  rw [e];omega

theorem trunc_lt (hb : 1<b) (k : ℕ) : L b*trunc b k < b^k := by
  have h := Nat.mul_div_le (b^k-1) (L b)
  have : 0<b^k := by positivity
  unfold trunc
  omega

theorem trunc_max (hb : 1<b) : t≤trunc b k ↔ L b*t < b^k := by
  rw [trunc,Nat.le_div_iff_mul_le (positive hb),mul_comm]
  have : 0<b^k := by positivity
  omega

theorem upper (hb : 1<b) (k : ℕ) : Z b (b^k) ≤ trunc b k :=
  (trunc_max hb).mpr (ceiling hb (by positivity))

theorem shift (hp : 1<p) (ht : 0<t) (k : ℕ) : σ p (p^k*t) = σ p t := by
  simp [σ,digits_base_pow_mul hp ht]

theorem mass (a : List ℕ) (h : ∀ i ∈ a, i<p) : a.sum ≤ a.length*(p-1) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm x]
    exact Nat.add_le_add (ih h.2) (by omega)

theorem powerBound (h : p ∈ b.primeFactors) (hk : 0<k) : σ p (b^k) < b*k := by
  obtain ⟨hp,⟨c,rfl⟩,hne⟩ := mem_primeFactors.mp h
  have hc : 0<c := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
  rw [mul_pow,shift hp.one_lt (by positivity)]
  have cp : c < p^c := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
  have h₁ : c^k < p^(c*k) := by rw [pow_mul];exact Nat.pow_lt_pow_left cp hk.ne'
  have h₂ := (digits_length_le_iff hp.one_lt _).mpr h₁
  apply lt_of_le_of_lt (mass _ (fun _ hd => digits_lt_base hp.one_lt hd))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂)
  rw [mul_assoc p c k,mul_comm p]
  exact Nat.mul_lt_mul_of_pos_left (show p-1<p by have := hp.two_le;omega) (by positivity)

end
end Trail
