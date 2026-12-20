import URT.Clock

namespace URT

structure Base (n T : Nat) where
  bit : Nat → Bool
  step : ∀ t, t%n+1 < n → bit (t+(n+1)) = bit t
  avoid : ∀ t r, 0 < r → ¬ T ∣ r → ∃ j, j < span n r ∧
    (t+j)%(n+1) ≠ 0 ∧ bit (t+j) ≠ bit (t+j+n*(n+1)*r)

end URT
