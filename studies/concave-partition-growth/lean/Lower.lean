import Padding

noncomputable section
namespace ConeCount
open Finset


open Real

def growth (n : ℕ) : ℝ := log (count n)
def sizeLog (n : ℕ) : ℝ := 1 + log n

theorem size_pos (n : ℕ) : 0 < sizeLog n :=
  add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _)

theorem level {n : ℕ} (hn : 16 ≤ n) : ∃ s : ℕ, cap s ≤ n ∧ n < cap (s+1) := by
  let P (s : ℕ) := cap s ≤ n
  let d : DecidablePred P := fun s => inferInstanceAs (Decidable (cap s ≤ n))
  let s := Nat.findGreatest P n
  have u : cap s ≤ n := Nat.findGreatest_spec (P := P) (Nat.zero_le _) (by simpa [P,cap])
  have v : s+1 ≤ n := by
    have a : 0 < (16^s : ℕ)^3 := by positivity
    have b := Nat.le_mul_of_pos_right (16*(s+1)) a
    rw [cap] at u
    omega
  exact ⟨s,u,lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self s) v)⟩

theorem level_size {s n : ℕ} (h : n < cap (s+1)) :
    (n:ℝ) ≤ 131072*(s+1)*(16^s)^3 := by
  have a : cap (s+1) ≤ 131072*(s+1)*(16^s)^3 := by
    rw [cap,pow_succ 16 s]
    nlinarith [Nat.zero_le (s*(16^s)^3)]
  exact_mod_cast (h.le.trans a)

theorem level_log {s n : ℕ} (hn : 0 < n) (h : n < cap (s+1)) :
    sizeLog n ≤ 64*((s:ℝ)+1) := by
  have u := log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ 16*((s:ℝ)+1+1)*(16^(s+1))^3 by exact_mod_cast h.le)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_pow] at u
  push_cast at u
  have a : log 16 ≤ 15 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]
  have b := log_le_sub_one_of_pos (show (0:ℝ) < (s:ℝ)+1+1 by positivity)
  unfold sizeLog
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem level_count {s n : ℕ} (h : cap s ≤ n) :
    ((s:ℝ)+1)*16^s ≤ 16*growth n := by
  have a : ((s:ℝ)+1)*16^s ≤ 8*((pool s).card:ℝ) := by exact_mod_cast (pool_size s).1
  have b := log_le_log (show (0:ℝ) < (2:ℝ)^(pool s).card by positivity)
    (show (2:ℝ)^(pool s).card ≤ (count n:ℝ) by exact_mod_cast many h)
  rw [log_pow] at b
  have c : (1:ℝ) / 2 ≤ log 2 := by
    norm_num at *
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold growth
  nlinarith [Nat.cast_nonneg (α := ℝ) (pool s).card]

theorem positive {n : ℕ} (hn : 16 ≤ n) : 0 < count n ∧ 0 < growth n := by
  obtain ⟨s,u,_⟩ := level hn
  have a := level_count u
  exact ⟨lt_of_lt_of_le (by positivity) (many u),
    by linarith [show 0 < ((s:ℝ)+1)*16^s by positivity]⟩

theorem lower {n : ℕ} (hn : 16 ≤ n) :
    (n:ℝ)*(sizeLog n)^2 ≤ 2^41*(growth n)^3 := by
  obtain ⟨s,u,v⟩ := level hn
  have h := size_pos n
  calc
    _ ≤ (131072*(s+1)*(16^s)^3 : ℝ) * (64*((s:ℝ)+1))^2 := by
      gcongr
      · exact level_size v
      · exact level_log (by omega) v
    _ = 2^29 * (((s:ℝ)+1)*16^s)^3 := by ring
    _ ≤ 2^29 * (16*growth n)^3 := by gcongr 2^29 * ?_^3; exact level_count u
    _ = _ := by ring

end ConeCount
