import Expression

noncomputable section
namespace Twos
open scoped Classical

/-- Binary Hamming weight. -/
def bits (n : ℕ) : ℕ :=
  if n = 0 then 0 else bits (n/2) + n%2
termination_by n
decreasing_by omega

theorem bits_zero : bits 0 = 0 := by rw [bits];simp

theorem bits_step (n : ℕ) : bits n = bits (n/2) + n%2 := by
  cases n with
  | zero => simp
  | succ n => rw [bits,ite_eq_right (by omega)]

theorem bits_even (n : ℕ) : bits (2*n) = bits n := by
  rw [bits_step];simp

theorem bits_odd (n : ℕ) : bits (2*n+1) = bits n+1 := by
  rw [bits_step, show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]

theorem bits_two : bits 2 = 1 := by
  rw [bits_step,show 2/2=1 by decide,bits_step 1]
  simp [bits_zero]

theorem bits_pos {n : ℕ} (h : 0 < n) : 1 ≤ bits n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [bits_step]
    by_cases he : n%2=1
    · omega
    have := ih (n/2) (by omega) (by omega)
    omega

theorem bits_succ (n : ℕ) : bits (n+1) ≤ bits n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [bits_step (n+1),bits_step n]
    by_cases he : n%2=1
    · rw [show (n+1)/2=n/2+1 by omega]
      have := ih (n/2) (by omega)
      omega
    · rw [show (n+1)/2=n/2 by omega];omega

theorem bits_add (a b : ℕ) : bits (a+b) ≤ bits a + bits b := by
  generalize h : a+b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [bits_zero];omega
    rw [bits_step n,bits_step a,bits_step b]
    have hh := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    by_cases he : a%2+b%2=2
    · rw [show n/2=a/2+b/2+1 by omega]
      have := bits_succ (a/2+b/2)
      omega
    · rw [show n/2=a/2+b/2 by omega];omega

theorem bits_mul (a b : ℕ) : bits (a*b) ≤ bits a * bits b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp [bits_zero]
    have hh := ih (a/2) (by omega)
    rw [bits_step a,add_mul]
    conv_lhs => rw [show a = 2*(a/2)+a%2 by omega,add_mul,mul_assoc]
    refine (bits_add _ _).trans ?_
    rw [bits_even]
    apply Nat.add_le_add hh
    rcases (show a%2=0 ∨ a%2=1 by omega) with he|he <;> simp [he,bits_zero]

theorem bits_div (a j : ℕ) : bits (a/2^j) ≤ bits a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    have := bits_step (a/2^j)
    omega

theorem bits_ones (m r : ℕ) : r ≤ bits ((m+1)*2^r-1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    have hp : 0 < (m+1)*2^r := by positivity
    rw [pow_succ,← mul_assoc,
      show (m+1)*2^r*2-1 = 2*((m+1)*2^r-1)+1 by omega,bits_odd]
    omega

theorem bits_tail {a b h j q : ℕ} (hb : 0 < b) (hb' : b ≤ 2^j)
    (he : a+b=2^h*q) (hq : 0 < q) : h ≤ j + bits a := by
  by_cases hh : h ≤ j
  · omega
  obtain ⟨r,hr⟩ : ∃ r, h=j+r := ⟨h-j,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m, q=m+1 := ⟨q-1,by omega⟩
  rw [hr,hm,pow_add,mul_assoc,mul_comm (2^r)] at he
  have hu : a/2^j = (m+1)*2^r-1 := by
    have hp : 0 < (m+1)*2^r := by positivity
    have hh : a = (2^j - b) + 2^j*((m+1)*2^r-1) := by
      rw [Nat.mul_sub_left_distrib,mul_one]; have hp2 := Nat.mul_le_mul_left (2^j) (show 1 ≤ _ from hp)
      rw [mul_one] at hp2
      omega
    rw [hh,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
  have hi := bits_ones m r
  rw [← hu] at hi
  have := bits_div a j
  omega

end Twos
