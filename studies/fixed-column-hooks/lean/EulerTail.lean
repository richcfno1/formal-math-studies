import Factors

noncomputable section
namespace ColumnHooks
open Finset PowerSeries

/-- A series with nonnegative coefficients and positive constant term. -/
structure Good (a : Series) : Prop where
  nn : ∀ n, 0 ≤ coeff n a
  start : 0 < coeff 0 a

def Full (a : Series) : Prop := ∀ n, 0 < coeff n a

variable {a b : Series}

theorem Good.mul (ha : Good a) (hb : Good b) : Good (a*b) := by
  constructor
  · intro n
    rw [coeff_mul]
    exact sum_nonneg fun p _ => mul_nonneg (ha.nn _) (hb.nn _)
  · simpa only [coeff_zero_eq_constantCoeff, map_mul] using mul_pos ha.start hb.start

theorem Good.full_mul (ha : Good a) (hb : Full b) : Full (a*b) := by
  intro n
  rw [coeff_mul]
  exact sum_pos' (fun p _ => mul_nonneg (ha.nn _) (hb _).le)
    ⟨(0,n), mem_antidiagonal.mpr (zero_add _), mul_pos ha.start (hb n)⟩

theorem Full.good (ha : Full a) : Good a := ⟨fun n => (ha n).le, ha 0⟩

theorem E_good (d : ℕ) : Good (E d) := by
  constructor
  · intro n; rw [E, coeff_mk]; split <;> simp
  · simp [E]

theorem E_one : Full (E 1) := by intro n; simp [E]

theorem P_good (n : ℕ) : Good (P n) := by
  induction n with
  | zero =>
    rw [P_zero]
    constructor
    · intro i; rw [coeff_one]; split <;> simp
    · simp
  | succ n ih => rw [P_succ]; exact ih.mul (E_good _)

theorem P_full (n : ℕ) : Full (P (n+1)) := by
  induction n with
  | zero => rw [P_succ, P_zero, one_mul]; exact E_one
  | succ n ih => rw [P_succ (n+1), mul_comm]; exact (E_good _).full_mul ih

/-- Inverse infinite Pochhammer product starting with parts of size t+1. -/
def segment (t n : ℕ) : Series := ∏ i ∈ range n, E (t+i+1)
def G (t : ℕ) : Series := mk fun n => coeff n (segment t n)

theorem segment_last (t n : ℕ) : segment t (n+1) = segment t n * E (t+n+1) :=
  prod_range_succ _ _

theorem segment_good (t n : ℕ) : Good (segment t n) := by
  induction n with
  | zero => simpa [segment,P] using P_good 0
  | succ n ih => rw [segment_last]; exact ih.mul (E_good _)

theorem G_good (t : ℕ) : Good (G t) := by
  constructor
  · intro n; rw [G, coeff_mk]; exact (segment_good _ _).nn _
  · rw [G, coeff_mk]; exact (segment_good _ _).start

theorem segment_stable (t i n : ℕ) (hi : i ≤ n) :
    coeff i (segment t n) = coeff i (G t) := by
  induction n, hi using Nat.le_induction with
  | base => rw [G, coeff_mk]
  | succ n hn ih =>
    have h : segment t (n+1) - X ^ (t+n+1) * segment t (n+1) = segment t n := by
      rw [← one_sub_mul, ← U, segment_last, mul_left_comm, U_E (by omega), mul_one]
    apply_fun coeff (R := ℤ) i at h
    rw [map_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero] at h
    exact h.trans ih

theorem segment_mul (a : Series) (t n : ℕ) :
    coeff n (a * segment t n) = coeff n (a * G t) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  rw [segment_stable t _ n (by omega)]

theorem G_split (s t : ℕ) : G s = segment s t * G (s+t) := by
  ext n
  rw [← segment_stable s n (t+n) (by omega), ← segment_mul]
  simp only [segment, prod_range_add, add_assoc]

theorem G_head (t : ℕ) : G t = E (t+1) * G (t+1) := by
  simpa [segment] using G_split t 1

theorem G_cut (t : ℕ) : G 0 = P t * G t := by
  simpa [segment,P] using G_split 0 t

theorem G_full : Full (G 0) := by
  rw [G_head, mul_comm]
  exact (G_good _).full_mul E_one

end ColumnHooks
