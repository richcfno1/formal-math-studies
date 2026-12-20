import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.DeriveFintype

namespace SUSP
inductive Family where | X | Y | Z deriving DecidableEq, Repr, Fintype
open Family

abbrev Row (I : Type) := Family × I
abbrev Edges (I : Type) := I → I → I → Prop

structure Linear {I : Type} (E : Edges I) : Prop where
  xy : ∀ {i j k l}, E i j k → E i j l → k = l
  yz : ∀ {i j k l}, E i j k → E l j k → i = l
  xz : ∀ {i j k l}, E i j k → E i l k → j = l

def target {I : Type} (s : Equiv.Perm I) (E : Edges I) (a b c : Row I) : Prop :=
    (a=b ∧ b=c) ∨
    (∃ i j k, a=(X,i) ∧ b=(Y,j) ∧ c=(Z,k) ∧ E i j k) ∨
    (∃ i, a=(Y,i) ∧ b=(Z,i) ∧ c=(X,i)) ∨
    (∃ i, a=(Z,i) ∧ b=(X,i) ∧ c=(Y,s i))

end SUSP
