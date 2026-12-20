import Std

namespace Grid

/-- A phase for each group of six slots, with disjoint pauses. -/
structure Clock (m A K : Nat) where
  c : Nat → Nat → Nat
  per : ∀ k t, t < m → c (k+K) t = c k t
  small : ∀ k t, t < m → c k t < 4
  step : ∀ k t, t < m → c (k+1) t = c k t ∨ c (k+1) t = (c k t + 1) % 4
  first : ∀ k, c k 0 = k%4
  next : ∀ k t, t+1 < m → c (k+1) t ≠ c k t ∨ c (k+1) (t+1) ≠ c k (t+1)
  avoid : ∀ k d, 0 < d → d < K →
    (∀ i, i < max 1 (d/A) → ∀ t, t < m → c (k+i+d) t = c (k+i) t) → False

/-- Each row contains A=n-1 letters. The doubled height exceeds A by two or three. -/
structure Shape (m A h : Nat) : Prop where
  min : 4 ≤ m
  low : 6*m+2 ≤ A
  high : A ≤ 6*m+7
  left : A+2 ≤ 2*h
  right : 2*h ≤ A+3

end Grid
