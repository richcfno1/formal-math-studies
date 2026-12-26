import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coefficientwise comparison of partition products

The difference for a unit inward shift of two part sizes contains a
factor (1-X)^2. Two unrestricted unit parts absorb it. We retain a
specific positive summand in order to prove eventual strictness.
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section

abbrev Series := PowerSeries ℤ

def Cone (P : Series) : Prop := ∀ n, 0 ≤ coeff n P

def Good (P : Series) : Prop := Cone P ∧ Cone (P - 1)

/-- One unrestricted part size. -/
def part (d : ℕ) : Series := PowerSeries.mk (fun n => if d ∣ n then 1 else 0)

/-- Retain one marked monomial and a pair of consecutive part sizes. -/
def Grant (a b : ℕ) (P : Series) : Prop :=
  Cone (P - X^a * (part b * part (b+1)))

variable {P Q : Series}

theorem cone_zero : Cone 0 := by intro n; simp

theorem cone_add (hp : Cone P) (hq : Cone Q) : Cone (P+Q) := by
  intro n
  rw [map_add]
  exact add_nonneg (hp n) (hq n)

theorem cone_mul (hp : Cone P) (hq : Cone Q) : Cone (P*Q) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)

theorem cone_X (n : ℕ) : Cone (X^n) := by
  intro j
  rw [coeff_X_pow]
  split <;> decide

theorem good_one : Good 1 := by
  simpa only [Good, sub_self, pow_zero] using And.intro (cone_X 0) cone_zero

theorem good_mul (hp : Good P) (hq : Good Q) : Good (P*Q) := by
  refine ⟨cone_mul hp.1 hq.1, ?_⟩
  rw [show P*Q - 1 = (P-1)*Q + (Q-1) by ring]
  exact cone_add (cone_mul hp.2 hq.1) hq.2

theorem good_pow (hp : Good P) (n : ℕ) : Good (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact good_one
  | succ n ih => rw [pow_succ]; exact good_mul ih hp

theorem good_prod {α : Type*} {s : Finset α} {f : α → Series}
    (h : ∀ i ∈ s, Good (f i)) : Good (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact good_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact good_mul (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem good_part (d : ℕ) : Good (part d) := by
  constructor
  · intro n
    rw [part, coeff_mk]
    split <;> decide
  · intro n
    rw [map_sub, part, coeff_mk, coeff_one]
    by_cases h : n = 0
    · simp [h]
    · rw [ite_eq_right h]
      split <;> decide

theorem part_inverse {d : ℕ} (h : 0 < d) : (1 - X^d) * part d = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one, part, coeff_mk, coeff_mk]
  by_cases hn : n = 0
  · simp [hn, h.ne']
  rw [ite_eq_right hn]
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd]
    have ha : d ∣ n - d ↔ d ∣ n := by
      simpa only [Nat.sub_add_cancel hd] using (Nat.dvd_add_self_right (n := n-d) (m := d)).symm
    simp [ha]
  · rw [ite_eq_right hd, ite_eq_right (fun hdv => hd (Nat.le_of_dvd (by omega) hdv))]
    simp

theorem grant_cone {a b : ℕ} (h : Grant a b P) : Cone P := by
  unfold Grant at h
  simpa only [sub_add_cancel] using
    cone_add h (cone_mul (cone_X a) (good_mul (good_part b) (good_part (b+1))).1)

theorem grant_add {a b : ℕ} (hp : Grant a b P) (hq : Cone Q) : Grant a b (P+Q) := by
  unfold Grant
  rw [add_sub_right_comm]
  exact cone_add hp hq

theorem grant_mul {a b : ℕ} (hp : Grant a b P) (hq : Good Q) : Grant a b (P*Q) := by
  rw [show P*Q = P + P*(Q-1) by ring]
  exact grant_add hp (cone_mul (grant_cone hp) hq.2)

theorem good_geom {m : ℕ} (hm : 0 < m) : Good (∑ i ∈ range m, (X : Series)^i) := by
  have h : Cone (∑ i ∈ (range m).erase 0, (X : Series)^i) := by
    intro n
    rw [map_sum]
    exact sum_nonneg fun i _ => cone_X i n
  rw [← add_sum_erase _ _ (mem_range.mpr hm), pow_zero, Good, add_sub_cancel_left]
  exact ⟨cone_add good_one.1 h, h⟩

theorem spread_identity {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    part 1 ^ 2 * (part a * part (b+1) - part (a+1) * part b) =
      X^a * (part a * part (a+1)) *
        (part b * part (b+1) * ∑ i ∈ range (b-a), (X : Series)^i) := by
  have h : (1 - (X : Series)^(a+1)) * (1-X^b) - (1-X^a)*(1-X^(b+1)) =
      (1-X)^2 * X^a * ∑ i ∈ range (b-a), X^i := by
    rw [show (1-X)^2 * X^a * ∑ i ∈ range (b-a), (X : Series)^i =
      (1-X) * (X^a * ((1-X) * ∑ i ∈ range (b-a), X^i)) by ring,
      mul_neg_geom_sum, mul_sub (X^a), ← pow_add, Nat.add_sub_of_le hab.le,
      pow_succ, pow_succ]
    ring
  have h1 := part_inverse (show 0 < 1 by decide)
  rw [pow_one] at h1
  calc
    _ = part 1 ^ 2 * (((1-X^(a+1)) * part (a+1)) * ((1-X^b)*part b) *
        (part a * part (b+1)) - ((1-X^a) * part a) * ((1-X^(b+1)) * part (b+1)) *
        (part (a+1) * part b)) := by
          rw [part_inverse (Nat.succ_pos _), part_inverse (ha.trans hab), part_inverse ha,
            part_inverse (Nat.succ_pos _), one_mul, one_mul, one_mul]
    _ = part 1 ^ 2 * ((1-X^(a+1)) * (1-X^b) - (1-X^a)*(1-X^(b+1))) *
        (part a * part (a+1) * (part b * part (b+1))) := by ring
    _ = ((1-X) * part 1)^2 * (X^a * (part a * part (a+1)) *
        (part b * part (b+1) * ∑ i ∈ range (b-a), X^i)) := by rw [h]; ring
    _ = _ := by rw [h1, one_pow, one_mul]

theorem spread_smooth {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Cone (part 1 ^ 2 * (part a * part (b+1) - part (a+1) * part b)) := by
  rw [spread_identity ha hab]
  exact cone_mul (cone_mul (cone_X _) (good_mul (good_part _) (good_part _)).1)
    (good_mul (good_mul (good_part _) (good_part _)) (good_geom (by omega))).1

theorem spread_win {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Grant a a (part 1 ^ 2 * (part a * part (b+1) - part (a+1) * part b)) := by
  rw [spread_identity ha hab]
  exact grant_mul (by unfold Grant; rw [sub_self]; exact cone_zero)
    (good_mul (good_mul (good_part _) (good_part _)) (good_geom (by omega)))

theorem spread_seed :
    Grant 1 2 (part 1 * (part 1 * part 3 - part 2 * part 2)) := by
  have h := spread_identity (show 0 < 1 by decide) (show 1 < 2 by decide)
  have hi := part_inverse (show 0 < 1 by decide)
  rw [pow_one] at hi
  have hm : part 1 * (part 1 * part 3 - part 2 * part 2) =
      X^1 * (part 2 * part (2+1)) * part 2 := by
    rw [pow_one]
    have cancel (P Q : Series) (hh : part 1 * P = part 1 * Q) : P = Q := by
      have hh' := congrArg (fun R => (1-X) * R) hh
      simpa only [← mul_assoc, hi, one_mul] using hh'
    apply cancel
    rw [← mul_assoc, ← sq, h]
    simp only [show 2 - 1 = 1 by rfl, sum_range_one, pow_zero, mul_one, pow_one]
    ring
  rw [hm]
  exact grant_mul (by unfold Grant; rw [sub_self]; exact cone_zero) (good_part _)

end
end Cylinder
