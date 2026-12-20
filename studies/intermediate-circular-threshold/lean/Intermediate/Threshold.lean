import Std

/-! Integer endpoint inequalities for periodic readings of finite circles.
The cutoff is fixed before the length is chosen. -/

namespace Intermediate

def AtLength (n a b m : Nat) : Prop :=
  ∃ w : Nat → Fin n, (∀ i, w (i+m) = w i) ∧
    ∀ i r p : Nat, r ≤ m → 0 < p → p ≤ r →
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) → b*r ≤ a*p

def Upper (n a b : Nat) : Prop := ∃ N : Nat, ∀ m, N ≤ m → AtLength n a b m

end Intermediate
