import URT.Basic

namespace URT

def span (n r : Nat) : Nat := max (2*r+1) (((n+1)*r+3)/4)

/-- The phase may change only at the last group of each row along
the progression of step n+1. A comparison at a whole number of full
cycles must see a difference within span n r groups. -/
structure Clock (n : Nat) where
  bit : Nat → Bool
  step : ∀ t, t%n+1 < n → bit (t+(n+1)) = bit t
  avoid : ∀ t r, 0 < r → ∃ j, j < span n r ∧
    bit (t+j) ≠ bit (t+j+n*(n+1)*r)

def phase (n t : Nat) := (t/n+n-t%n)/(n+1)

end URT
