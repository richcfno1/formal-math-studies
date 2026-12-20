import Words

/-! A triangular recurrence determines all positive-order finite
differences of a symmetric profile on positions 0 through N. -/
namespace Water

def delta (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,i => F i
  | k+1,i => delta F k (i+1) - delta F k i

structure Profile (N : ℕ) (F : ℕ → ℝ) where
  a : ℕ → ℕ → ℝ
  c : ℝ
  base : ∀ i, i ≤ N → F i = c - a i 0 - a (N-i) 0
  split : ∀ r k, r+k < N → a r k = a (r+1) k + a r (k+1)
  nonneg : ∀ r k, r+k ≤ N → 0 ≤ a r k

namespace Profile
variable {N i j k : ℕ} {F : ℕ → ℝ} (P : Profile N F)

def Positive := ∀ i k, i+k ≤ N → 0 < P.a i k

include P in
theorem symmetry (h : i ≤ N) : F i = F (N-i) := by
  rw [P.base i h,P.base (N-i) (by omega),Nat.sub_sub_self h]
  ring

theorem antitone (h : i ≤ j) (l : j+k ≤ N) : P.a j k ≤ P.a i k := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j a ih =>
    exact (show P.a (j+1) k ≤ P.a j k by
      rw [P.split j k (by omega)]
      exact le_add_of_nonneg_right (P.nonneg _ _ (by omega))).trans (ih (by omega))

theorem decreasing (u : P.Positive) (h : i < j) (l : j+k ≤ N) : P.a j k < P.a i k := by
  apply (P.antitone (show i+1 ≤ j from h) l).trans_lt
  rw [P.split i k (by omega)]
  exact lt_add_of_pos_right _ (u _ _ (by omega))

theorem formula (h : i+k+1 ≤ N) :
    delta F (k+1) i =
      (if k%2 = 0 then P.a i (k+1) else -P.a i (k+1)) -
        P.a (N-(i+k+1)) (k+1) := by
  induction k generalizing i with
  | zero =>
    rw [delta,delta,delta,P.base _ (by omega),P.base _ (by omega)]
    rw [P.split i 0 (by omega)]
    have q := P.split (N-(i+1)) 0 (by omega)
    rw [show N-(i+1)+1 = N-i by omega] at q
    simp only [Nat.add_zero,↓reduceIte]
    linarith
  | succ k ih =>
    rw [delta,ih (i := i+1) (by omega),ih (i := i) (by omega)]
    have q := P.split (N-(i+(k+1)+1)) (k+1) (by omega)
    rw [show N-(i+(k+1)+1)+1 = N-(i+k+1) by omega] at q
    rw [show i+1+k+1 = i+(k+1)+1 by omega]
    have s := P.split i (k+1) (by omega)
    split_ifs <;> first | omega | linarith

theorem even_formula (h : i + (2*k+2) ≤ N) :
    delta F (2*k+2) i = -P.a i (2*k+2) - P.a (N-(i+(2*k+2))) (2*k+2) := by
  rw [P.formula (k := 2*k+1) (by omega)]
  simp only [show ¬(2*k+1)%2 = 0 by omega,↓reduceIte]
  rfl

theorem odd_formula (h : i + (2*k+1) ≤ N) :
    delta F (2*k+1) i = P.a i (2*k+1) - P.a (N-(i+(2*k+1))) (2*k+1) := by
  rw [P.formula (k := 2*k) (by omega)]
  simp only [show (2*k)%2 = 0 by omega,↓reduceIte]
  rfl

end Profile
end Water
