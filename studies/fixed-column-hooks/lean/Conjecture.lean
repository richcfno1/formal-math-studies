import Gap

noncomputable section
namespace ColumnHooks
open Finset PowerSeries

/-- Cuthbertson's second summand, indexed exactly as on p. 13. Here
`P j` stands for 1/(q;q)ⱼ and `G (k-1)` stands for 1/(qᵏ;q)∞. -/
def column (m k : ℕ) : Series :=
  X ^ (m+k-1) * G (k-1) *
    ∑ l ∈ Icc 1 k, (X : Series) ^ ((m-1)*(k-l)) *
      poch (m-1) (l-1) * P (l-1) * P (k-l)

def difference (m k : ℕ) := parts (m-1) - column m k

theorem column_eq (d t : ℕ) : column (d+1) (t+1) = hooks d t := by
  have h : (∑ l ∈ Icc 1 (t+1), (X : Series) ^ (d*(t+1-l)) *
      poch d (l-1) * P (l-1) * P (t+1-l)) = T d t := by
    unfold T mix
    refine sum_bij' (fun l _ => (t+1-l, l-1)) (fun p _ => p.2+1)
      (fun l hl => ?_) (fun p hp => ?_) (fun l hl => ?_) (fun p hp => ?_) (fun l _ => ?_)
    · rw [mem_Icc] at hl; rw [mem_antidiagonal]; omega
    · rw [mem_antidiagonal] at hp; rw [mem_Icc]; omega
    · rw [mem_Icc] at hl; omega
    · rw [mem_antidiagonal] at hp; ext <;> simp only <;> omega
    · simp only [B]; ring
  simp only [column, Nat.add_sub_cancel, h, hooks, shifted]
  rw [show d+1+(t+1)-1 = d+(t+1) by omega, pow_add]
  ring

theorem G_skip (t : ℕ) : U (t+1) * G 0 = P t * G (t+1) := by
  rw [G_cut t, G_head t, mul_left_comm, ← mul_assoc (U _), U_E (by omega), one_mul]

theorem parts_gap (d t : ℕ) :
    parts d - X ^ (t+1) * parts d = X ^ d * (E d * (P t * G (t+1))) := by
  rw [← G_skip, U, parts]
  ring

theorem difference_factor (r t : ℕ) :
    difference (r+2) (t+1) =
    X ^ (r+1) * (E (r+1) * (P t * G (t+1))) +
    X ^ (t+1 + (2*(r+1)+t)) * (G t * L r t) := by
  rw [difference,column_eq (r+1), show r+2-1=r+1 by omega, hooks, ← parts_gap,
    pow_add _ (t+1) (2*(r+1)+t), mul_assoc ((X : Series) ^ (t+1)), ← gap_factor]
  ring

theorem all_columns {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ coeff n (difference m k) := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, k = t+1 := ⟨k-1,by omega⟩
  rw [difference_factor, map_add]
  apply add_nonneg
  · rw [coeff_X_pow_mul']
    split
    · exact ((E_good _).mul ((P_good _).mul (G_good _))).nn _
    · exact le_rfl
  · exact (coeff_support (tail_full _ _) _ _).1

theorem strict_iff {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (n : ℕ) :
    0 < coeff n (difference m k) ↔ m-1 ≤ n := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, k = t+2 := ⟨k-2,by omega⟩
  have h := (G_good (t+2)).full_mul (P_full t)
  rw [mul_comm] at h
  rw [difference_factor, map_add]
  constructor
  · intro ha
    by_contra hn
    rw [coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero] at ha
    exact (lt_irrefl _) ha
  · intro hn
    exact add_pos_of_pos_of_nonneg
      ((coeff_support ((E_good _).full_mul h) _ _).2.mpr hn)
      (coeff_support (tail_full _ _) _ _).1

/-- INTEGERS 25 (2025), A28, p. 13, Conjecture 1. -/
theorem conjecture_one {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) (n : ℕ) :
    0 ≤ coeff n (difference m k) ∧ (0 < coeff n (difference m k) ↔ m-1 ≤ n) :=
  ⟨all_columns hm (by omega) n, strict_iff hm (by omega) n⟩

theorem optimal_shift {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (n : ℕ) :
    coeff (n+k) (column m k) ≤ coeff n (parts (m-1)) ∧
    (coeff n (parts (m-1)) = coeff (n+k) (column m k) ↔ n < 2*(m-1)+k-1) := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, k = t+1 := ⟨k-1,by omega⟩
  rw [column_eq (r+1), hooks, coeff_X_pow_mul, show r+2-1=r+1 by omega]
  have h := sharp_stability (show 1 ≤ r+1 by omega) t n
  rw [map_sub] at h
  omega

end ColumnHooks
