import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Rainbow

abbrev Ink := Bool × Bool
abbrev Row := Fin 5 → Ink
abbrev Word := ℤ → Ink

abbrev E : Ink := (false,false)
abbrev R : Ink := (true,false)
abbrev B : Ink := (false,true)
abbrev X : Ink := (true,true)

def mass (x : Ink) := x.1.toNat + x.2.toNat

def covered (x a b c : Ink) := x ≠ E ∨
  ((a.1 ∨ b.1 ∨ c.1) ∧ (a.2 ∨ b.2 ∨ c.2))

def Period (k : ℕ) (x : Word) := ∀ i, x (i+5*k)=x i

def Dominating (k : ℕ) (u v : Word) :=
  Period k u ∧ Period k v ∧ ∀ i,
    covered (u i) (u (i-1)) (u (i+1)) (v i) ∧ covered (v i) (v (i-k)) (v (i+k)) (u i)

def weight (k : ℕ) (u v : Word) :=
  ∑ i ∈ Finset.range (5*k), (mass (u i)+mass (v i))

def Attains (k m : ℕ) := ∃ u v, Dominating k u v ∧ weight k u v=m

def Minimum (k m : ℕ) := Attains k m ∧ ∀ r, Attains k r → m ≤ r

def proposed (k : ℕ) := 4*k+
  if k%10=2 ∨ k%10=8 then 0 else if k%10=5 ∨ k%10=9 then 1 else
  if k%10=1 ∨ k%10=6 ∨ k%10=7 then 2 else 3

def Sharpness := ∀ k : ℕ, 3 < k → Minimum k (proposed k)

def includes (a b : Ink) := (a.1 → b.1) ∧ (a.2 → b.2)

def join (a b : Ink) : Ink := (a.1 || b.1,a.2 || b.2)

def miss (p a b : Ink) : Ink := if p=E then (!(a.1 || b.1),!(a.2 || b.2)) else E

def rot (u : Row) : Row := ![u 1,u 2,u 3,u 4,u 0]

def rev (u : Row) : Row := ![u 4,u 0,u 1,u 2,u 3]

def total (u : Row) := mass (u 0)+mass (u 1)+mass (u 2)+mass (u 3)+mass (u 4)

def subset (u v : Row) := ∀ j, includes (u j) (v j)

def cup (u v : Row) : Row := fun j => join (u j) (v j)

structure Col where
  x : Row
  y : Row

def turn (c : Col) : Col := ⟨rot c.x,rot c.y⟩

def cost (c : Col) := total c.x+total c.y

def request (y : Row) : Row := fun j => miss (y j) (rev y j) (rot y j)

def inside (c : Col) := subset (request c.y) c.x

def demand (c : Col) : Row := fun j => miss (c.x j) (c.y j) E

def outside (a : Row) (c : Col) (b : Row) := subset (demand c) (cup a b)

def okay (a c b : Col) := inside c ∧ outside a.x c b.x

def Twist (k : ℕ) (F : ℤ → Col) := ∀ i, F (i+k)=turn (F i)

def Legal (k : ℕ) (F : ℤ → Col) := Twist k F ∧ ∀ i, okay (F (i-1)) (F i) (F (i+1))

theorem testIn (p a b v : Ink) : covered p a b v ↔ includes (miss p a b) v := by
  simp only [covered,miss,includes]
  by_cases h : p=E <;> simp [h]; grind

theorem testOut (p a b v : Ink) : covered p a b v ↔ includes (miss p v E) (join a b) := by
  simp only [covered,miss,includes,join]
  by_cases h : p=E <;> simp [h,E]; grind

theorem rot_total (u : Row) : total (rot u)=total u := by
  change mass (u 1)+mass (u 2)+mass (u 3)+mass (u 4)+mass (u 0)=_
  unfold total
  omega

theorem turn_cost (c : Col) : cost (turn c)=cost c := by simp [cost,turn,rot_total]

theorem five (c : Col) : turn (turn (turn (turn (turn c))))=c := by
  have h (u : Row) : rot (rot (rot (rot (rot u))))=u := by funext j; fin_cases j <;> rfl
  simp [turn,h]

theorem rev_rot (u : Row) : rev (rot u)=u := by funext j; fin_cases j <;> rfl
theorem rot_rev (u : Row) : rot (rev u)=u := by funext j; fin_cases j <;> rfl

theorem turn_ok (a c b : Col) : okay (turn a) (turn c) (turn b) ↔ okay a c b := by
  have aux (u v : Row) : subset (rot u) (rot v) ↔ subset u v := by
    constructor
    · intro h j
      fin_cases j
      · exact h 4
      · exact h 0
      · exact h 1
      · exact h 2
      · exact h 3
    intro h j
    fin_cases j
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 0
  have req : request (rot c.y)=rot (request c.y) := by funext j; fin_cases j <;> rfl
  have dem : demand (turn c)=rot (demand c) := by funext j; fin_cases j <;> rfl
  have cp : cup (rot a.x) (rot b.x)=rot (cup a.x b.x) := by funext j; fin_cases j <;> rfl
  unfold okay inside outside
  rw [dem]
  simp only [turn,req,cp,aux]

end Rainbow
