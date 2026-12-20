import Square
namespace Trail
noncomputable section
open Nat
variable {p n j m : ℕ}

theorem concatenate (hp : 1<p) (hn : n<p^j) :
    σ p (n+p^j*m) = σ p n + σ p m := by
  by_cases h : m=0
  · simp [h,σ]
  have e := (digits_length_le_iff hp _).mpr hn
  have a := digits_append_zeroes_append_digits (k:=j-(p.digits n).length) (n:=n)
    hp (Nat.pos_of_ne_zero h)
  rw [Nat.add_sub_of_le e] at a
  simp [σ,←a]

def total (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | a+1, n => total p a (n%p^(2^a)) + total p a (n/p^(2^a))

theorem total_eq (hp : 1<p) (a n : ℕ) (h : n<p^(2^a)) : σ p n = total p a n := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero,pow_one] at h
    by_cases e : n=0
    · simp [e,σ,total]
    · simp [σ,digits_of_lt _ _ e h,total]
  | succ a ih =>
    have l := Nat.mod_lt n (show 0<p^(2^a) by positivity)
    have u : n/p^(2^a)<p^(2^a) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,←Nat.mul_two,←pow_succ]
      exact h
    have e := concatenate (m:=n/p^(2^a)) hp l
    rw [Nat.mod_add_div] at e
    rw [e,total,ih _ l,ih _ u]

end
end Trail
