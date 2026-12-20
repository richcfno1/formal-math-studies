import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Shevelev
noncomputable section
variable {R : Type*} [CommRing R]

def D (x : R) : ℕ → R
  | 0 => 1
  | n+1 => D x n * (x-n-1)

def B (y : R) : ℕ → R
  | 0 => 1
  | n+1 => B y n * (y+n)

def S (x y : R) : ℕ → R
  | 0 => 0
  | n+1 => D x n + S x y n * (y+n)

def E (x : R) (m : ℕ) := S (x+m) (x+m) m
def O (x : R) (m : ℕ) := 2*(x+2*m)*E x m + D (x+m) m

theorem D_add (x : R) (a b : ℕ) : D x (a+b) = D x a * D (x-a) b := by
  induction b with
  | zero => simp [D]
  | succ b ih => rw [← Nat.add_assoc,D,D.eq_2 _ b,ih]; push_cast; ring

theorem B_add (x : R) (a b : ℕ) : B x (a+b) = B x a * B (x+a) b := by
  induction b with
  | zero => simp [B]
  | succ b ih => rw [← Nat.add_assoc,B,B.eq_2 _ b,ih]; push_cast; ring

theorem S_add (x y : R) (a b : ℕ) :
    S x y (a+b) = D x a * S (x-a) (y+a) b + S x y a * B (y+a) b := by
  induction b with
  | zero => simp [B,S]
  | succ b ih =>
    rw [← Nat.add_assoc,S,S.eq_2 _ _ b,B.eq_2 _ b,D_add,ih]
    push_cast
    ring

theorem B_rev (x : R) (a : ℕ) : B (x-a) a = D x a := by
  induction a with
  | zero => simp [B,D]
  | succ a ih =>
    rw [D,Nat.add_comm a 1,B_add _ 1]
    push_cast
    rw [show x-(1+a)+1=x-a by ring,ih,B,B]
    ring

theorem D_rev (y : R) (a : ℕ) : D (y+a) a = B y a := by
  rw [← B_rev,add_sub_cancel_right]

theorem S_rev (x y : R) (a : ℕ) : S (y+a) (x-a) a = S x y a := by
  induction a with
  | zero => simp [S]
  | succ a ih =>
    rw [S.eq_2 x y,Nat.add_comm a 1,S_add _ _ 1]
    push_cast
    rw [show y+(1+a)-1=y+a by ring,show x-(1+a)+1=x-a by ring,ih,B_rev]
    simp [D,S]
    ring

theorem fold_odd (x : R) (m : ℕ) (h : 2*(m:R)+1=0) :
    S (x+m) (x+m) (2*m+1) = D (x+m) m * O x m := by
  rw [show 2*m+1=m+1+m by omega,S_add _ _ (m+1),S,D]
  push_cast
  rw [show x+m-(m+1)=x+m+m by linear_combination -h,
      show x+m+(m+1)=x+m-m by linear_combination h,
      S_rev,B_rev]
  unfold O E
  linear_combination -(D (x+m) m * S (x+m) (x+m) m)*h

theorem map_D {T : Type*} [CommRing T] (f : R →+* T) (x : R) (a : ℕ) :
    f (D x a) = D (f x) a := by
  induction a with
  | zero => simp [D]
  | succ a ih => simp [D,ih]

theorem map_S {T : Type*} [CommRing T] (f : R →+* T) (x y : R) (a : ℕ) :
    f (S x y a) = S (f x) (f y) a := by
  induction a with
  | zero => simp [S]
  | succ a ih => simp [S,ih,map_D]

end
end Shevelev
