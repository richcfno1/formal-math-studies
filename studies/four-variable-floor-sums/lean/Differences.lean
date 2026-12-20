import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace Floors

/-- Forward differences, keeping repeated steps as separate positions. -/
def diff (f : ℤ → ℤ) : List ℤ → ℤ → ℤ
  | [], x => f x
  | a :: A, x => diff f A (x+a) - diff f A x

/-- The signed inclusion-exclusion sum, with both endpoints included. -/
def S (m : ℤ) (A : List ℤ) (K : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (K+1), diff (fun x => x/m) A i

/-- Discrete primitive through the origin, extended to negative arguments. -/
def F (m x : ℤ) : ℤ :=
  (∑ i ∈ Finset.range x.natAbs, (i : ℤ)/m) + ((-x).toNat : ℤ)

theorem F_zero (m : ℤ) : F m 0 = 0 := by simp [F]

theorem F_neg (m x : ℤ) : F m (-x) = F m x + x := by
  unfold F
  rw [Int.natAbs_neg]
  omega

theorem F_step (m : ℤ) (hm : 0 < m) (x : ℤ) : F m (x+1) - F m x = x/m := by
  cases x with
  | ofNat i =>
    change F m ((i:ℤ)+1) - F m i = (i:ℤ)/m
    unfold F
    rw [show ((i:ℤ)+1).natAbs = i+1 by omega, Finset.sum_range_succ]
    rw [show (i:ℤ).natAbs = i by omega]
    omega
  | negSucc i =>
    rw [show Int.negSucc i + 1 = -(i:ℤ) by omega, Int.negSucc_ediv i hm,
      Int.negSucc_eq, F_neg, F_neg]
    change _ = -((i:ℤ)/m + 1)
    unfold F
    rw [show ((i:ℤ)+1).natAbs = i+1 by omega, Finset.sum_range_succ]
    rw [show (i:ℤ).natAbs = i by omega]
    omega

theorem F_initial (m x : ℤ) (hx : 0 ≤ x) (h : x ≤ m) : F m x = 0 := by
  have e : ∑ i ∈ Finset.range x.natAbs, (i:ℤ) / m = 0 :=
    Finset.sum_eq_zero fun i hi => Int.ediv_eq_zero_of_lt (by omega)
      (by rw [Finset.mem_range] at hi; omega)
  unfold F
  rw [e]
  omega

theorem F_period (m : ℤ) (hm : 0 < m) (x : ℤ) : F m (x+m) = F m x + x := by
  have aux (t : ℤ) : F m (t+1+m) - F m (t+m) = F m (t+1) - F m t + 1 := by
    rw [show t+1+m=t+m+1 by omega, F_step m hm, F_step m hm,
      Int.add_ediv_of_dvd_right (dvd_refl m), Int.ediv_self (by omega)]
  induction x using Int.induction_on with
  | zero => rw [zero_add, F_zero, F_initial m m hm.le (le_refl m), add_zero]
  | succ i ih => have := aux i; omega
  | pred i ih =>
    have := aux (-(i:ℤ)-1)
    rw [sub_add_cancel] at this
    omega

theorem diff_perm (f : ℤ → ℤ) {A B : List ℤ} (p : A.Perm B) (x : ℤ) :
    diff f A x = diff f B x := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => rw [diff, diff, ih, ih x]
  | swap a b t =>
    simp only [diff]
    rw [show x+b+a=x+a+b by omega]
    omega
  | trans _ _ ih jh => exact (ih x).trans (jh x)

theorem diff_shift (f : ℤ → ℤ) (A : List ℤ) (a x : ℤ) :
    diff (fun t => f (t+a)) A x = diff f A (x+a) := by
  induction A generalizing x with
  | nil => rfl
  | cons b B ih =>
    rw [diff, diff, ih, ih, show x+b+a=x+a+b by omega]

theorem diff_affine (f : ℤ → ℤ) (A : List ℤ) (h : 2 ≤ A.length) (x : ℤ) :
    diff (fun t => f t + t) A x = diff f A x := by
  induction A generalizing x with
  | nil => simp at h
  | cons a A ih =>
    match A with
    | [] => simp at h
    | [b] => simp only [diff]; omega
    | b::c::B => rw [diff, ih (by simp), ih (by simp)]; rfl

theorem diff_period (m : ℤ) (hm : 0 < m) (A : List ℤ) (h : 2 ≤ A.length) (x : ℤ) :
    diff (F m) A (x+m) = diff (F m) A x := by
  rw [← diff_shift, funext (F_period m hm), diff_affine _ _ h]

theorem diff_mod (m : ℤ) (hm : 0 < m) (A B : List ℤ)
    (h : 3 ≤ A.length + B.length) (x : ℤ) :
    diff (F m) (A.map (m-·) ++ B) x = diff (F m) (A.map (-·) ++ B) x := by
  induction A generalizing B x with
  | nil => rfl
  | cons a A ih =>
    simp only [List.map_cons, List.cons_append]
    have hv : 2 ≤ (A.map (m-·) ++ B).length := by simp only [List.length_cons] at h; simp; omega
    have pm (L : List ℤ) : ((-a) :: (L ++ B)).Perm (L ++ (-a)::B) :=
      List.perm_cons_append_cons _ (List.Perm.refl _)
    calc
      _ = diff (F m) ((-a) :: (A.map (m-·) ++ B)) x := by
        rw [diff, diff, show x+(m-a)=x+(-a)+m by omega, diff_period m hm _ hv]
      _ = _ := by
        rw [diff_perm _ (pm _), ih ((-a)::B) (by simp at h ⊢; omega), ← diff_perm _ (pm _)]

theorem diff_negate (f : ℤ → ℤ) (A : List ℤ) (x : ℤ) :
    diff f (A.map (-·)) (-x) = diff (fun t => f (-t)) A x := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih =>
    rw [List.map_cons, diff, diff, show -x + -a = -(x+a) by omega, ih, ih]

/-- Use the sign for which the desired extremum is a maximum. -/
def E (m : ℤ) (A : List ℤ) : ℤ := -diff (F m) A 0

theorem reflect (m : ℤ) (hm : 0 < m) (A : List ℤ) (h : 3 ≤ A.length) :
    E m (A.map (m-·)) = E m A := by
  have e := diff_mod m hm A [] (by simpa) 0
  simp only [List.append_nil] at e
  have g := diff_negate (F m) A 0
  rw [neg_zero, funext (F_neg m), diff_affine _ _ (by omega)] at g
  unfold E
  rw [e,g]

theorem perm (m : ℤ) {A B : List ℤ} (h : A.Perm B) : E m A = E m B := by
  unfold E
  rw [diff_perm _ h]

theorem diff_step (m : ℤ) (hm : 0 < m) (A : List ℤ) (x : ℤ) :
    diff (F m) A (x+1) - diff (F m) A x = diff (fun t => t/m) A x := by
  induction A generalizing x with
  | nil => exact F_step m hm x
  | cons a A ih =>
    simp only [diff]
    rw [show x+1+a=x+a+1 by omega]
    have h1 := ih (x+a)
    have h2 := ih x
    omega

theorem prefix_eq (m : ℤ) (hm : 0 < m) (A : List ℤ) (n : ℕ) :
    E m ((n:ℤ)::A) = -(∑ i ∈ Finset.range n, diff (fun t => t/m) A i) := by
  have eq := Finset.sum_range_sub (fun i => diff (F m) A i) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, diff_step m hm] at eq
  rw [E, diff, zero_add, eq]

theorem identity (m : ℤ) (hm : 0 < m) (A : List ℤ) (K : ℕ) :
    E m (((K:ℤ)+1)::A) = -S m A K := by
  simpa [S] using prefix_eq m hm A (K+1)

end Floors
