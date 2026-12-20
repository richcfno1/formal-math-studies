import USP.Basic
namespace SUSP
variable {I : Type}

structure Perfect (E M : Edges I) : Prop where
  sub : ∀ {x y z}, M x y z → E x y z
  coverX : ∀ x, ∃ y z, M x y z
  coverY : ∀ y, ∃ x z, M x y z
  coverZ : ∀ z, ∃ x y, M x y z
  uniqX : ∀ {x y z y' z'}, M x y z → M x y' z' → y = y' ∧ z = z'
  uniqY : ∀ {x y z x' z'}, M x y z → M x' y z' → x = x' ∧ z = z'
  uniqZ : ∀ {x y z x' y'}, M x y z → M x' y' z → x = x' ∧ y = y'

def HasPM (E : Edges I) : Prop := ∃ M, Perfect E M

def HasAlt (E : Edges I) : Prop :=
  ∃ M, Perfect E M ∧ ∃ x y z, M x y z ∧ ¬ (x = y ∧ y = z)

end SUSP
