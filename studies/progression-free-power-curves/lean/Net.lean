import Tag
namespace Curved
noncomputable section

def level (n : ℕ) := (Nat.log 2 n).sqrt
def near (n : ℕ) := point (level n) (n/width (level n) + 1)

theorem belowSquare (n : ℕ) : n < 2^((level n+1)^2) :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<2) n)
    (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt' _))

theorem aboveSquare {n : ℕ} (hn : 0<n) : 2^(level n^2) ≤ n := by
  refine le_trans ?_ (Nat.pow_log_le_self 2 hn.ne')
  rw [sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)

theorem wide (m : ℕ) : 1<width m :=
  one_lt_pow₀ (by decide) (by omega)

theorem covered (n : ℕ) : Net (near n) := by
  refine ⟨level n,n/width (level n)+1,?_,rfl⟩
  by_cases h : 0<n
  · exact lt_of_le_of_lt (Nat.div_lt_self h (wide _)) (belowSquare _)
  · have e : 1<2^((level n+1)^2) := one_lt_pow₀ (by decide) (by positivity)
    simpa only [show n=0 by omega,Nat.zero_div,zero_add] using e

theorem distance (n : ℕ) : n < near n ∧ near n < n + 2*width (level n) := by
  obtain ⟨l,r⟩ := locate (level n) (n/width (level n)+1)
  have u := Nat.div_add_mod n (width (level n))
  have v := Nat.mod_lt n (show 0 < width (level n) from lt_trans (by decide) (wide _))
  simp only [Nat.mul_add,mul_one] at l r
  unfold near
  omega

def start (k : ℕ) := 2^((18*k)^2)

theorem small {k n : ℕ} (hn : start k ≤ n) : (2*width (level n))^k ≤ n := by
  have hn₀ : 0<n := lt_of_lt_of_le (by unfold start;positivity) hn
  have h : 18*k ≤ level n := by
    unfold start at hn
    rw [sq] at hn
    exact Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) hn)
  let m := level n
  have t : 9*(m+1)*k ≤ m^2 := by
    change 18*k ≤ m at h
    by_cases e : k=0
    · simp [e]
    · nlinarith
  apply le_trans _ (aboveSquare hn₀)
  calc
    _ ≤ (2^(9*(m+1)))^k := by
      apply Nat.pow_le_pow_left
      unfold width
      change 2*3^(5*(m+1)) ≤ _
      rw [pow_mul,pow_mul]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : m+1≠0) 2))
        (by rw [←mul_pow];exact Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) t

theorem subpower {k n : ℕ} (hn : start k ≤ n) : (near n - n)^k ≤ n :=
  le_trans (Nat.pow_le_pow_left (by have := distance n;omega) k) (small hn)

end
end Curved
