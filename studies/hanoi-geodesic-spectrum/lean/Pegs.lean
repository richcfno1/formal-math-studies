import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Nonempty lists store the largest disc first. Each move pays the
cost of the moving disc. Pegs are labelled 0, 1 and 2. -/

namespace DiskMetric

abbrev Peg := Fin 3

def third (p q : Peg) : Peg :=
  if p = q then p else if p ≠ 0 ∧ q ≠ 0 then 0 else if p ≠ 1 ∧ q ≠ 1 then 1 else 2

def State : List ℕ → Type
  | [] => Unit
  | _ :: l => Peg × State l

instance stateFintype : (l : List ℕ) → Fintype (State l)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: l => @instFintypeProd Peg (State l) inferInstance (stateFintype l)

def tower : (l : List ℕ) → Peg → State l
  | [],_ => ()
  | _ :: l,p => (p,tower l p)

def Positive (l : List ℕ) := ∀ w ∈ l, 0 < w

def cap : List ℕ → ℕ
  | [] => 0
  | w :: l => w + cap l + cap l

def digit (w : ℕ) (l : List ℕ) := w + cap l

def corner : (l : List ℕ) → State l → Peg → ℕ
  | [],_,_ => 0
  | w :: l,(q,x),p =>
    if q = p then corner l x p else digit w l + corner l x (third q p)

def direct (w : ℕ) (l : List ℕ) (x y : State l) :=
  corner l x 2 + w + corner l y 2

def via (w : ℕ) (l : List ℕ) (x y : State l) :=
  corner l x 1 + 2*w + cap l + corner l y 0

end DiskMetric
