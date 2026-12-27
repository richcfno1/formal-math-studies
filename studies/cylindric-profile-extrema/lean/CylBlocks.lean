import CylEuler

/-!
# Periodic repetitions and a strict coefficient certificate
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section

variable {N a b n : ℕ}

theorem consecutive_parts (hb : 0 < b) (hn : b*(b-1) ≤ n) :
    0 < coeff n (part b * part (b+1)) := by
  have he : b-1 ≤ n/b := (Nat.le_div_iff_mul_le hb).mpr (by rwa [mul_comm])
  have hr : n%b ≤ n/b := by have := Nat.mod_lt n hb; omega
  let p : ℕ × ℕ := (b * (n/b - n%b), (b+1) * (n%b))
  have h : p ∈ antidiagonal n := by
    rw [mem_antidiagonal]
    change b * (n/b - n%b) + (b+1) * (n%b) = n
    have hp := Nat.mul_le_mul_left b hr
    rw [Nat.mul_sub_left_distrib, add_mul, one_mul]
    have := Nat.div_add_mod n b
    omega
  rw [coeff_mul]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ =>
    mul_nonneg ((good_part b).1 i.1) ((good_part (b+1)).1 i.2)) h)
  simp [p, part, coeff_mk]

theorem grant_strict {P : Series} (hg : Grant a b P) (hb : 0 < b)
    (hn : a + b*(b-1) ≤ n) : 0 < coeff n P := by
  have hle := hg n
  rw [map_sub, sub_nonneg, coeff_X_pow_mul', ite_eq_left (show a ≤ n by omega)] at hle
  exact (consecutive_parts hb (show b*(b-1) ≤ n-a by omega)).trans_le hle

def tail (N L d : ℕ) : Series := ∏ j ∈ range L, part (d + (j+1)*N)

def row (N L d : ℕ) : Series := part d * tail N L d

def euler (N L : ℕ) (w : ℕ → ℕ) : Series :=
  ∏ d ∈ range (N+1), row N L d ^ w d

theorem tail_good (N L d : ℕ) : Good (tail N L d) := good_prod fun _ _ => good_part _

theorem row_good (N L d : ℕ) : Good (row N L d) := good_mul (good_part _) (tail_good _ _ _)

theorem euler_good (N L : ℕ) (w : ℕ → ℕ) : Good (euler N L w) :=
  good_prod fun _ _ => good_pow (row_good _ _ _) _

theorem tail_comp (N L : ℕ) (ha : 0 < a) (hab : a < b) :
    Cone (part 1 ^ 2 * (tail N L a * tail N L (b+1) - tail N L (a+1) * tail N L b)) := by
  induction L with
  | zero => simp [tail, cone_zero]
  | succ L ih =>
    let s := (L+1)*N
    have h := spread_smooth (a := a+s) (b := b+s) (by omega) (by omega)
    rw [Nat.add_right_comm a s 1, Nat.add_right_comm b s 1] at h
    have ht (d : ℕ) : tail N (L+1) d = tail N L d * part (d+s) := prod_range_succ _ _
    simp only [ht]
    convert cone_add (cone_mul ih (good_mul (good_part (a+s)) (good_part (b+1+s))).1)
      (cone_mul h (good_mul (tail_good N L (a+1)) (tail_good N L b)).1) using 1
    ring

/-- Split off the first block, then use its two unit factors when
comparing all later blocks. -/
theorem row_comp (L : ℕ) (ha : 0 < a) (hab : a < b) :
    Grant a a (part 1 ^ 2 * (row N L a * row N L (b+1) - row N L (a+1) * row N L b)) := by
  have h := grant_mul (spread_win ha hab)
    (good_mul (tail_good N L (a+1)) (tail_good N L b))
  have g := cone_mul (tail_comp N L ha hab) (good_mul (good_part a) (good_part (b+1))).1
  unfold row
  convert grant_add h g using 1
  ring

theorem row_seed (L : ℕ) :
    Grant 1 2 (part 1 * (row N L 1 * row N L 3 - row N L 2 * row N L 2)) := by
  have h := grant_mul spread_seed (good_mul (tail_good N L 2) (tail_good N L 2))
  have g := cone_mul (tail_comp N L (show 0 < 1 by decide) (show 1 < 2 by decide))
    (good_part 3).1
  unfold row
  convert grant_add h g using 1
  ring

def add (w : ℕ → ℕ) (a d : ℕ) : ℕ := w d + if d = a then 1 else 0

def pair (w : ℕ → ℕ) (a b : ℕ) := add (add w a) b

theorem euler_add (L : ℕ) (w : ℕ → ℕ) (ha : a ≤ N) :
    euler N L (add w a) = euler N L w * row N L a := by
  unfold euler add
  simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero,
    prod_ite_eq', mem_range, Nat.lt_succ_of_le ha, ite_true]

theorem euler_pair (L : ℕ) (w : ℕ → ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    euler N L (pair w a b) = euler N L w * (row N L a * row N L b) := by
  rw [pair, euler_add _ _ hb, euler_add _ _ ha, mul_assoc]

theorem peel {w : ℕ → ℕ} (ha : 0 < w a) : ∃ v : ℕ → ℕ, w = add v a := by
  refine ⟨fun d => if d = a then w d - 1 else w d, ?_⟩
  funext d
  by_cases h : d = a
  · subst d; simp [add, Nat.sub_add_cancel ha]
  simp [add, h]

theorem euler_shift (L : ℕ) (w : ℕ → ℕ) (hw : 2 ≤ w 1)
    (ha : 0 < a) (hab : a < b) (hb : b < N) :
    Grant a a (euler N L (pair w a (b+1)) - euler N L (pair w (a+1) b)) := by
  obtain ⟨v,rfl⟩ := peel (show 0 < w 1 by omega)
  have hv : 0 < v 1 := by simp [add] at hw; omega
  obtain ⟨z,rfl⟩ := peel hv
  rw [euler_pair _ _ (by omega) (by omega), euler_pair _ _ (by omega) (by omega),
    euler_add _ _ (by omega), euler_add _ _ (by omega)]
  convert grant_mul (row_comp (N := N) L ha hab)
    (good_mul (euler_good N L z) (good_pow (tail_good N L 1) 2)) using 1
  unfold row
  ring

theorem euler_seed (L : ℕ) (w : ℕ → ℕ) (hw : 0 < w 1) (hn : 3 ≤ N) :
    Grant 1 2 (euler N L (pair w 1 3) - euler N L (pair w 2 2)) := by
  obtain ⟨v,rfl⟩ := peel hw
  rw [euler_pair _ _ (by omega) hn, euler_pair _ _ (by omega) (by omega),
    euler_add _ _ (by omega)]
  convert grant_mul (row_seed (N := N) L)
    (good_mul (euler_good N L v) (tail_good N L 1)) using 1
  unfold row
  ring

end
end Cylinder
