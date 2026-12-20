import Dyadic

namespace Tangrams
variable {q k m r : ℕ}

theorem logTwo_upper (hk : 1 ≤ k) : logTwo k ≤ (k.log2 : ℝ) + 1 := by
  have a : (0 : ℝ) < k := by exact_mod_cast hk
  have g : (k : ℝ) ≤ 2^(k.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=k)).le
  have t := Real.log_le_log a g
  rw [Real.log_pow, Nat.cast_add,Nat.cast_one] at t
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr t

theorem floor_large (h : 2^m ≤ k) : m ≤ k.log2 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) h

/-- A uniform three-logarithm obstruction, using exact integer floors. -/
theorem three_logs (hk : 2^256 ≤ k) (a : Admits q k) :
    k.log2 + k.log2.log2 < q + (k.log2.log2 + 2).log2 + 3 := by
  have M := floor_large hk
  have H := floor_large (m:=8) M
  exact fine_bound (Nat.log2_self_le (by omega : k ≠ 0)) Nat.lt_log2_self
    (Nat.log2_self_le (by omega)) H a

theorem dyadic_gap (hk : 2^(2^(2*r+8)) ≤ k) (a : Admits q k) : k.log2 + r < q := by
  have M := floor_large hk
  have H := floor_large M
  have h := Nat.two_pow_pos (2*r+8)
  have h' := Nat.two_pow_pos (2^(2*r+8))
  exact coarse_bound (Nat.log2_self_le (by omega : k ≠ 0)) Nat.lt_log2_self
    (Nat.log2_self_le (by omega)) H a

theorem divergence (C : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ q, Admits q k → logTwo k + C < (q : ℝ) := by
  obtain ⟨r,d⟩ := exists_nat_gt C
  refine ⟨2^(2^(2*r+8)),?_⟩
  intro k g p a
  have h := dyadic_gap g a
  have t : (k.log2 : ℝ) + 1 + (r : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show k.log2 + 1 + r ≤ p by omega)
  have l := logTwo_upper ((Nat.two_pow_pos _).trans_le g)
  exact (add_lt_add_of_le_of_lt l d).trans_le t

theorem no_eventual_upper : ¬EventualUpper := by
  rintro ⟨C,K,f⟩
  obtain ⟨N,b⟩ := divergence C
  obtain ⟨q,a,h⟩ := f (max K N) (le_max_left _ _)
  exact (b _ (le_max_right _ _) q a).not_ge h

theorem problem1_false : ¬Problem1 := by
  rintro ⟨C,f⟩
  apply no_eventual_upper
  refine ⟨C,1,?_⟩
  intro k hk
  obtain ⟨q,t,h⟩ := f k hk
  exact ⟨q,t.1,h⟩

end Tangrams
