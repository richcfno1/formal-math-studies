import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete integration on a finite rectangle, including its boundary. -/
namespace Monge
open Finset

abbrev Axis (n : ℕ) := Fin (n + 1)
abbrev Grid (n m : ℕ) := Axis n → Axis m → ℝ
abbrev Cut (n m : ℕ) := Fin n × Fin m

variable {n m : ℕ}

/-- The first k atoms, with k a count rather than an index. -/
def front (a : Axis n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then a i else 0

theorem front_zero (a : Axis n → ℝ) : front a 0 = 0 := by simp [front]

theorem front_full (a : Axis n → ℝ) : front a (n+1) = ∑ i, a i := by
  exact sum_congr rfl fun i _ => ite_eq_left i.isLt

theorem front_sub (a b : Axis n → ℝ) (k : ℕ) :
    front (a - b) k = front a k - front b k := by
  unfold front
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  split <;> simp

theorem front_step (a : Axis n → ℝ) (i : Axis n) :
    front a (i.val + 1) = front a i.val + a i := by
  have h : front a (i.val+1) - front a i.val =
      ∑ j, if i = j then a i else 0 := by
    unfold front
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
      have h : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [h, hij]
  simp at h
  linarith

theorem front_ext {a b : Axis n → ℝ} (h : ∀ k, k ≤ n+1 → front a k = front b k) :
    a = b := by
  funext i
  have hu := h (i.val+1) i.isLt
  rw [front_step, front_step, h i.val i.isLt.le] at hu
  exact add_left_cancel hu

theorem front_diff (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ n+1) :
    front (fun i : Axis n => f (i.val+1) - f i.val) k = f k - f 0 := by
  induction k with
  | zero => simp [front_zero]
  | succ k ih =>
    let i : Axis n := ⟨k, hk⟩
    rw [show k = i.val from rfl, front_step, ih (by omega)]
    ring

theorem front_le (a b : Axis n → ℝ) {k l : ℕ} (h : k ≤ l)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, 0 ≤ b i) :
    front a k ≤ front b l := by
  apply sum_le_sum
  intro i _
  split_ifs <;> first | exact hab i | exact hb i | omega | exact le_rfl

theorem front_gap (a : Axis n → ℝ) {h : ℝ} (hh : 0 < h)
    (ha : ∀ i, h ≤ a i) {i j : Fin n} (hij : i < j) :
    front a (i.val+1) + h ≤ front a (j.val+1) := by
  have hmono : front a (i.val+1) ≤ front a j.val :=
    front_le a a hij (fun _ => le_rfl) fun k => hh.le.trans (ha k)
  rw [show j.val = j.castSucc.val from rfl, front_step]
  exact add_le_add hmono (ha _)

def rows (P : Grid n m) (i : Axis n) := ∑ j, P i j
def cols (P : Grid n m) (j : Axis m) := ∑ i, P i j
def cdf (P : Grid n m) (k l : ℕ) := front (fun i => front (P i) l) k

def Plan (a : Axis n → ℝ) (b : Axis m → ℝ) (P : Grid n m) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ rows P = a ∧ cols P = b

theorem cdf_add (P Q : Grid n m) (k l : ℕ) :
    cdf (P + Q) k l = cdf P k l + cdf Q k l := by
  unfold cdf front
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  · simp

theorem cdf_sub (P Q : Grid n m) (k l : ℕ) :
    cdf (P - Q) k l = cdf P k l - cdf Q k l := by
  have h := cdf_add (P-Q) Q k l
  rw [sub_add_cancel] at h
  linarith

theorem cdf_rows (P : Grid n m) (k : ℕ) :
    cdf P k (m+1) = front (rows P) k := by
  simp only [cdf, front_full]
  rfl

theorem cdf_cols (P : Grid n m) (l : ℕ) :
    cdf P (n+1) l = front (cols P) l := by
  rw [cdf, front_full]
  unfold front cols
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  split <;> simp_all

theorem cdf_le {a : Axis n → ℝ} {b : Axis m → ℝ} {P : Grid n m}
    (hp : Plan a b P) {k l : ℕ} (hk : k ≤ n+1) (hl : l ≤ m+1) :
    cdf P k l ≤ min (front a k) (front b l) := by
  obtain ⟨hn, rfl, rfl⟩ := hp
  rw [← cdf_rows, ← cdf_cols]
  have h : ∀ i u, 0 ≤ front (P i) u :=
    fun i u => sum_nonneg fun j _ => by split <;> [exact hn i j; exact le_rfl]
  exact le_min (front_le _ _ le_rfl
    (fun i => front_le _ _ hl (fun _ => le_rfl) (hn i)) (fun i => h i _))
    (front_le _ _ hk (fun _ => le_rfl) (fun i => h i _))

end Monge
