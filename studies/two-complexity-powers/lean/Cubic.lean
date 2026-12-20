import Weight

noncomputable section
namespace Twos
open scoped Classical


variable {a b i j n c : ℕ}

theorem weight_sum (ea : Build a i) (eb : Build b j) (h : b ≤ a)
    (ha : bits a*a^3 ≤ (2^i)^3) (hb : bits b*b^3 ≤ (2^j)^3) :
    bits (a+b)*(a+b)^3 ≤ (2^(i+j))^3 := by
  obtain ⟨pa,_,da⟩ := ea.lower
  obtain ⟨pb,_,db⟩ := eb.lower
  have ba := bits_pos (show 0<a by omega)
  have bb := bits_pos (show 0<b by omega)
  rw [pow_add,mul_pow]
  by_cases ht : b=2
  · subst b
    by_cases hs : a=2
    · subst a
      rw [show 2+2=2*2 by decide,bits_even,bits_two]
      rw [bits_two] at ha hb
      exact Nat.mul_le_mul ha hb |>.trans' (by decide)
    have hs1 : 2 * (a+2) ≤ 3*a := by omega
    have hs2 : bits (a+2) ≤ 2 * bits a := by
      have := bits_add a 2
      rw [bits_two] at this
      omega
    have hs3 := Nat.mul_le_mul hs2 (Nat.pow_le_pow_left hs1 3)
    rw [mul_pow,mul_pow] at hs3
    rw [bits_two] at hb
    have hs4 : bits (a+2) * (8 * (a+2)^3) ≤ 54 * (bits a * a^3) :=
      hs3.trans (by apply le_of_eq;ring)
    rw [← mul_assoc,mul_comm (bits _),mul_assoc] at hs4
    have hs5 := Nat.mul_le_mul_left ((2^i)^3) hb
    omega
  have hs1 : a + b ≤ 2*a := by omega
  have hs2 : bits (a+b) ≤ 2 * bits a * bits b := by
    have := bits_add a b
    nlinarith
  have hs3 := Nat.mul_le_mul hs2 (Nat.pow_le_pow_left hs1 3)
  rw [mul_pow] at hs3
  refine hs3.trans (le_trans ?_ (Nat.mul_le_mul ha hb))
  calc
    _ = bits a * a^3 * (bits b * 2^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ <|
      le_trans (by decide : 2^4 ≤ 4^3) (Nat.pow_le_pow_left (by omega) 3))

theorem Build.cubic (e : Build n c) : bits n * n^3 ≤ (2^c)^3 := by
  induction e with
  | two => rw [bits_two];decide
  | @add a b i j ea eb ha hb =>
    rcases le_total b a with h|h
    · exact weight_sum ea eb h ha hb
    · rw [add_comm a,add_comm i];exact weight_sum eb ea h hb ha
  | @mul a b i j ea eb ha hb =>
    rw [pow_add,mul_pow,mul_pow]
    refine le_trans (Nat.mul_le_mul_right _ (bits_mul a b)) ?_
    rw [mul_mul_mul_comm (bits a)]
    exact Nat.mul_le_mul ha hb

def rho (n c : ℕ) : ℕ := (2^c)^3/n^3

theorem rho_mul (ea : Build a i) (eb : Build b j) :
    rho a i * rho b j ≤ rho (a*b) (i+j) := by
  have pa := ea.lower.1
  have pb := eb.lower.1
  unfold rho
  rw [Nat.le_div_iff_mul_le (by positivity),pow_add,mul_pow,mul_pow,mul_mul_mul_comm]
  exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem weight_le_rho (ea : Build a i) (eb : Build b j) :
    bits a ≤ rho (a+b) (i+j) := by
  have pa := ea.lower.1
  have pb := eb.lower.1
  have hu : a+b ≤ 2^j * a := by
    have := Nat.mul_le_mul_right a eb.upper
    nlinarith
  unfold rho
  rw [Nat.le_div_iff_mul_le (by positivity),add_comm i,pow_add,mul_pow]
  exact (Nat.mul_le_mul_left (bits a) (Nat.pow_le_pow_left hu 3)).trans (by
    rw [mul_pow,mul_left_comm]
    exact Nat.mul_le_mul_left _ ea.cubic)

theorem sum_bound (ea : Build a i) (eb : Build b j) (h : b ≤ a)
    {q k : ℕ} (he : a+b = 2^k*q) (hq : 3 ≤ q) :
    2*k+1 ≤ i+j+rho (a+b) (i+j) := by
  have hi : 2^k < (2:ℕ)^i := by
    have hp : 0 < (2:ℕ)^k := by positivity
    have := Nat.mul_le_mul_left (2^k) hq
    have := ea.upper
    omega
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi
  have hw := bits_tail (lt_of_lt_of_le (by decide) eb.lower.1) eb.upper he (by omega)
  have := weight_le_rho ea eb
  omega

end Twos
