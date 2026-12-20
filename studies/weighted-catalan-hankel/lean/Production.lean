import Ballot

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

variable (A B : R)

def seed : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => A * seed (n+1) + B * seed n

def col : ℕ → ℕ → R
  | 0 => fun j => seed A B (j+1) - seed A B j
  | 1 => seed A B
  | r+2 => fun j => ∑ k ∈ range j, col (r+1) k

theorem col_step (r j : ℕ) :
    col A B (r+2) (j+1) = col A B (r+2) j + col A B (r+1) j := by
  simp only [col, sum_range_succ]

theorem col_low {s r : ℕ} (h : s < r) : col A B r s = 0 := by
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp [show s=0 by omega, col, seed]
    | succ r =>
      rw [col]
      exact sum_eq_zero fun k hk => ih (by have := mem_range.mp hk; omega)

theorem col_edge (r : ℕ) : col A B r r = 1 := by
  induction r with
  | zero => simp [col,seed]
  | succ r ih =>
    cases r with
    | zero => simp [col,seed]
    | succ r =>
      rw [col_step, ih, col_low A B (show r+1 < r+2 by omega),zero_add]

theorem pref_zero (j : ℕ) : pref (col A B 0) j = (A-1)*col A B 0 j +
    (2*A+B-2)*col A B 1 j + (A+B-1)*col A B 2 j := by
  have g : ∀ k, col A B 0 (k+1) =
      (A-1)*col A B 0 k + (A+B-1)*col A B 1 k := by
    intro k
    simp only [col, seed]
    ring
  unfold pref
  simp_rw [g, sum_add_distrib, ← mul_sum]
  have e : (∑ k ∈ range (j+1), col A B 0 k) = seed A B (j+1) := by
    simp only [col,sum_range_sub,seed,sub_zero]
  rw [e,sum_range_succ]
  simp only [col]
  ring

theorem pref_one (j : ℕ) :
    pref (col A B 1) j = col A B 0 j + 2*col A B 1 j + col A B 2 j := by
  have e := sum_range_succ' (seed A B) (j+1)
  rw [sum_range_succ, sum_range_succ, seed,add_zero] at e
  simp only [pref,col,← e]
  ring

theorem pref_tail (r j : ℕ) :
    pref (col A B (r+2)) j =
      col A B (r+1) j + 2*col A B (r+2) j + col A B (r+3) j := by
  unfold pref
  simp_rw [col_step A B r, sum_add_distrib]
  rw [sum_range_succ,sum_range_succ (col A B (r+1)) j]
  simp only [col]
  ring

def row (n r : ℕ) := transform (col A B r) n

theorem row_low {s r : ℕ} (h : s < r) : row A B s r = 0 := by
  unfold row transform
  apply sum_eq_zero
  intro k hk
  rw [col_low A B (show k < r by have := mem_range.mp hk; omega),mul_zero]

theorem row_edge (s : ℕ) : row A B s s = 1 := by
  unfold row transform
  rw [sum_range_succ,edge,col_edge,one_mul,sum_eq_zero,zero_add]
  exact fun k hk => mul_eq_zero_of_right _ (col_low A B (mem_range.mp hk))

theorem row_zero (n : ℕ) : row A B (n+1) 0 = (A-1)*row A B n 0 +
    (2*A+B-2)*row A B n 1 + (A+B-1)*row A B n 2 := by
  unfold row
  rw [produce]
  simp only [transform,pref_zero,mul_add,sum_add_distrib,mul_sum]
  congr 2 <;> try congr 1
  all_goals funext; ring

theorem row_tail (n r : ℕ) : row A B (n+1) (r+1) =
    row A B n r + 2 * row A B n (r+1) + row A B n (r+2) := by
  unfold row
  rw [produce]
  have e : ∀ j, pref (col A B (r+1)) j =
      col A B r j + 2*col A B (r+1) j + col A B (r+2) j := by
    cases r with
    | zero => exact pref_one A B
    | succ r => exact pref_tail A B r
  simp only [transform,e,mul_add,sum_add_distrib,mul_sum]
  congr 2
  apply sum_congr rfl
  intros
  ring

end CatalanHankel
