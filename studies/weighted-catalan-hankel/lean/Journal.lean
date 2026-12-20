import Weights

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

open Complex Matrix

def fib (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => k * fib k (n+1) + fib k n

def target : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => I * target (n+1) + target n

noncomputable def coefficient (k n : ℕ) : ℂ :=
  ∑ j ∈ Icc 1 n, (j : ℂ) / ↑(2*n-j) * ↑((2*n-j).choose (n-j)) * I^j * ↑(fib k j)

noncomputable def journalMatrix (k n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  of fun i j => coefficient k (i.val + j.val)

theorem initial (f : ℕ → ℂ) : literal I f 1 = I ↔ f 1 = 1 := by
  simp [literal,weight,show 2*1-1=1 by omega]

theorem identify (k : ℂ) (f : ℕ → ℂ) (h : f 0 = 0) (g : literal I f 1 = I)
    (r : ∀ n, f (n+2) = k * f (n+1) + f n) : f = seed k 1 := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => simpa only [seed] using h
  | one => exact (initial f).mp g
  | more n ih0 ih1 => rw [r,seed,one_mul,ih0,ih1]

theorem fib_seed (k n : ℕ) : (fib k n : ℂ) = seed (k : ℂ) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fib,seed]
  | one => simp [fib,seed]
  | more n ih0 ih1 => simp [fib,seed,ih0,ih1]

theorem journal_formula (k n : ℕ) : coefficient k n = literal I (seed (k : ℂ) 1) n := by
  unfold coefficient literal
  simp_rw [fib_seed]
  refine sum_bij' (fun j _ => j-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr (by omega)
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro j _
    omega
  intro j hj
  have := mem_Icc.mp hj
  rw [show j-1+1=j by omega]
  rfl

theorem target_closed (n : ℕ) :
    target n = -(I^(n+1) * U 1 n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [target,U]
  | one => simp [target,U,I_sq]
  | more n ih0 ih1 =>
    rw [target,ih0,ih1,U]
    linear_combination -(I^(n+1) * U 1 n) * I_sq

theorem conjecture_three (k n : ℕ) : (journalMatrix k n).det = target n := by
  have h : journalMatrix k n = hankel (literal I (seed (k : ℂ) 1)) (n+1) := by
    ext i j
    exact journal_formula k _
  rw [h,weighted_det,target_closed,I_sq,show (2:ℂ) + -1*1=1 by ring]

theorem literal_conjecture : ∀ k : ℕ, 0 < k → ∀ n : ℕ,
    (of (fun i j : Fin (n+1) =>
       ∑ s ∈ Icc 1 (i.val + j.val),
         (s : ℂ) / ↑(2*(i.val+j.val)-s) *
           ↑((2*(i.val+j.val)-s).choose (i.val+j.val-s)) * I^s * ↑(fib k s))).det =
      target n :=
  fun k _ n => conjecture_three k n

theorem triple (n : ℕ) : U (1 : R) (n+3) = -U 1 n := by
  rw [U,U]
  ring

theorem pattern (n : ℕ) : U (1 : ℂ) n = 0 ↔ 3 ∣ n := by
  match n with
  | 0 => simp [U]
  | 1 => simp [U]
  | 2 => norm_num [U]
  | n+3 => rw [triple,neg_eq_zero,pattern n]; omega

theorem singular (k n : ℕ) : (journalMatrix k n).det = 0 ↔ 3 ∣ n := by
  rw [conjecture_three,target_closed,neg_eq_zero,mul_eq_zero,pattern]
  simp [pow_ne_zero _ I_ne_zero]

theorem display (k : ℕ) :
    (journalMatrix k 0).det = 0 ∧ (journalMatrix k 1).det = 1 ∧
    (journalMatrix k 2).det = I ∧ (journalMatrix k 3).det = 0 ∧ (journalMatrix k 4).det = I := by
  simp only [conjecture_three]
  simp [target,I_mul_I]

end CatalanHankel
