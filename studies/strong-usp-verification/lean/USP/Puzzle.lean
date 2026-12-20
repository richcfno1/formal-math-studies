import USP.Defs
namespace SUSP
open Family

def good (a b c : Prop) : Prop := (a → b → c) ∧ (a → c → b) ∧ (b → c → a)

def survives {R C : Type} (p : R → C → Family) (a b c : R) : Prop :=
  ∀ v, good (p a v = X) (p b v = Y) (p c v = Z)

def exactlyTwo (a b c : Prop) : Prop :=
  (a ∧ b ∧ ¬ c) ∨ (a ∧ c ∧ ¬ b) ∨ (b ∧ c ∧ ¬ a)

/-- Standard strong USP permutation criterion for a table of distinct rows.
The letters X,Y,Z encode 1,2,3. -/
def Strong {R C : Type} (p : R → C → Family) : Prop :=
  ∀ f g h : Equiv.Perm R, (f = g ∧ g = h) ∨
    ∃ i v, exactlyTwo (p (f i) v = X) (p (g i) v = Y) (p (h i) v = Z)

end SUSP
