import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace GP

abbrev Word := ℤ → ℕ

def Cyclic (n : ℤ) (x : Word) := ∀ i, x (i+n)=x i

def gap (a b c : ℕ) := max a (max b c) - min a (min b c)

def outer (x y : Word) (i : ℤ) := gap (x (i-1)) (x (i+1)) (y i)

def inner (k : ℤ) (x y : Word) (i : ℤ) := gap (y (i-k)) (y (i+k)) (x i)

def Local (k : ℤ) (x y : Word) (i : ℤ) :=
  outer x y i ≠ outer x y (i+1) ∧ inner k x y i ≠ inner k x y (i+k) ∧
  outer x y i ≠ inner k x y i

def Proper (k : ℤ) (x y : Word) := ∀ i, Local k x y i

def Admits (n k : ℤ) (q : ℕ) :=
  ∃ x y, Cyclic n x ∧ Cyclic n y ∧ (∀ i, 1 ≤ x i ∧ x i ≤ q ∧ 1 ≤ y i ∧ y i ≤ q) ∧
   Proper k x y

def Realizes (n k : ℤ) (q : ℕ) :=
  ∃ x y, Cyclic n x ∧ Cyclic n y ∧ (∀ i, x i < q ∧ y i < q) ∧ Proper k x y

def Optimum (n k : ℤ) (q : ℕ) := Admits n k q ∧ ∀ r, Admits n k r → q ≤ r

def predicted (n k : ℤ) : ℕ :=
  if n=3 ∧ k=1 ∨ n=6 ∧ k=2 then 4 else if n%2=0 ∧ k%2=1 then 2 else 3

def Conjecture41 := ∀ n k : ℤ, 3 ≤ n → 1 ≤ k → 2*k < n → Optimum n k (predicted n k)

variable {n k : ℤ} {q : ℕ}

def raise (x : Word) : Word := fun i => x i + 1

theorem shifted (k : ℤ) (x y : Word) : Proper k (raise x) (raise y) ↔ Proper k x y := by
  have a (r s t : ℕ) : gap (r+1) (s+1) (t+1)=gap r s t := by unfold gap; omega
  simp only [Proper,Local,outer,inner,raise,a]

theorem equivalent : Admits n k q ↔ Realizes n k q := by
  constructor
  · rintro ⟨x,y,p,t,b,d⟩
    let a : Word := fun i => x i-1
    let c : Word := fun i => y i-1
    have e : raise a=x := by funext i; simp [raise,a]; have := b i; omega
    have f : raise c=y := by funext i; simp [raise,c]; have := b i; omega
    exact ⟨a,c,fun i => by simp [a,p i],fun i => by simp [c,t i],
      fun i => by dsimp [a,c]; have := b i; omega,(shifted k a c).mp (by rwa [e,f])⟩
  · rintro ⟨x,y,p,t,b,d⟩
    exact ⟨raise x,raise y,fun i => by simp [raise,p i],fun i => by simp [raise,t i],
      fun i => by dsimp [raise]; have := b i; omega,(shifted k x y).mpr d⟩

theorem shiftMul {x : Word} (p : Cyclic n x) (i z : ℤ) : x (i+n*z)=x i := by
  induction z using Int.induction_on with
  | zero => simp
  | succ j h =>
    rw [show i+n*((j:ℤ)+1)=i+n*j+n by ring,p,h]
  | pred j h =>
    rw [←p (i+n*(-(j:ℤ)-1)),show i+n*(-(j:ℤ)-1)+n=i+n*(-(j:ℤ)) by ring,h]

theorem reduced {x : Word} (p : Cyclic n x) (i : ℤ) : x i=x (i%n) := by
  calc
    _ = x (i%n+n*(i/n)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := shiftMul p _ _

theorem data (h : Realizes n k q) : 2 ≤ q := by
  obtain ⟨x,y,_,_,b,d⟩ := h
  have A := b (-1)
  have B := b 0
  have C := b 1
  have D := b 2
  have t := (d 0).1
  norm_num [outer,gap] at t
  omega

end GP
