import Journal
namespace Boubaker
noncomputable section
open Nat
def h (r s : ℤ) := hankel (D r s)
def bounded (a : ℕ → ℤ) := ∃ m : ℕ, ∀ n, |a n| ≤ (m:ℤ)
def repeats (a : ℕ → ℤ) (k : ℕ) := ∀ n, a (n+k)=a n

variable (r s : ℤ)

theorem init : h r s 0=1 ∧ h r s 1=2-s ∧ h r s 2=2-s-r^2 ∧
    h r s 3=(2-r^2)*(2-s)-1 := by
  simp only [h,hankel,determinant,d,wedge,sol,wave]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem recurrence (n : ℕ) : h r s (n+4)+h r s n=(2-r^2)*h r s (n+2) := by
  simp only [h,hankel,determinant]
  linear_combination recur r s (n+1)

theorem stepFour (e : (2-r^2)^2=4) (n : ℕ) :
    h r s (n+8)+h r s n=2*h r s (n+4) := by
  linear_combination recurrence r s n + (2-r^2)*recurrence r s (n+2) +
    recurrence r s (n+4) + h r s (n+4)*e

theorem drift (e : (2-r^2)^2=4) (n k : ℕ) :
    h r s (n+4*k) = h r s n + k*(h r s (n+4)-h r s n) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k a b =>
    rw [show n+4*(k+2)=n+4*k+8 by omega]
    rw [show n+4*(k+1)=n+4*k+4 by omega] at b
    push_cast at b ⊢
    linear_combination stepFour r s e (n+4*k) + 2*b-a

theorem noDrift (e : (2-r^2)^2=4) (u : bounded (h r s)) (n : ℕ) :
    h r s (n+4)=h r s n := by
  obtain ⟨m,b⟩ := u
  have a := (abs_le.mp (b n))
  have c := (abs_le.mp (b (n+4*(2*m+1))))
  rw [drift r s e] at c
  push_cast at c
  by_contra ne
  rcases lt_or_gt_of_ne ne with v|v
  · nlinarith [show h r s (n+4) ≤ h r s n-1 by omega]
  · nlinarith [show h r s (n+4) ≥ h r s n+1 by omega]

theorem grows (p : 4<r^2) (m l : ℕ) (b : ∀ n, l≤n → |h r s n| ≤ (m:ℤ)) :
    ∀ n, l≤n → h r s n=0 := by
  induction m generalizing l with
  | zero => exact fun n hn => abs_nonpos_iff.mp (by simpa using b n hn)
  | succ m ih =>
    have sm : ∀ n, l+2≤n → |h r s n| ≤ (m:ℤ) := by
      intro n hn
      obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
      have c := (abs_add_le (h r s (j+4)) (h r s j)).trans
        (add_le_add (b _ (by omega)) (b _ (by omega)))
      rw [recurrence,abs_mul] at c
      push_cast at c
      by_contra! e
      have f : (3:ℤ) ≤ |2-r^2| := by rw [abs_of_nonpos (by omega : 2-r^2≤0)]; omega
      nlinarith [show (m:ℤ)+1 ≤ |h r s (j+2)| by omega]
    intro n hn
    have f := ih (l+2) sm
    have a := recurrence r s n
    rw [f (n+4) (by omega),f (n+2) (by omega)] at a
    simpa using a

end
end Boubaker
