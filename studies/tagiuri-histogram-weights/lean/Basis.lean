import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

abbrev Pair := ℤ × ℤ
abbrev Term := List ℤ × List Pair

def offset (a : Pair) : ℤ := a.1 + a.2

def left (a : Pair) (v : Term) : Term := (0 :: offset a :: v.1, v.2)
def right (a : Pair) (v : Term) : Term := (v.1, a :: v.2)

def expand : List Pair → List Term
| [] => [([],[])]
| a::s => (expand s).map (left a) ++ (expand s).map (right a)

def factor (n i : ℤ) : ℤ := Int.fib (n+i)
def coeff (n : ℤ) (a : Pair) : ℤ :=
  (-1)^n.natAbs * Int.fib a.1 * Int.fib a.2

def evalTerm (n : ℤ) (v : Term) : ℤ :=
  (v.1.map (factor n)).prod * (v.2.map (coeff n)).prod

def endpoints (p : List Pair) := p.map Prod.fst ++ p.map Prod.snd

theorem tagiuri (n x y : ℤ) :
    Int.fib (n+x) * Int.fib (n+y) =
    Int.fib n * Int.fib (n+(x+y)) + (-1)^n.natAbs * Int.fib x * Int.fib y := by
  have e : Int.fib (n + 1) = Int.fib (n-1) + Int.fib n := by
    simpa [show n-1+2=n+1 by omega] using Int.fib_add_two (n-1)
  have f : Int.fib (n - 1 - 1) = Int.fib n - Int.fib (n-1) := by
    have h := Int.fib_eq_fib_add_two_sub_fib_add_one (n-1-1)
    rwa [show n-1-1+2=n by omega,show n-1-1+1=n-1 by omega] at h
  rw [←add_assoc, Int.fib_add n y, Int.fib_add (n+x) y, show n+x-1=n-1+x by omega,
    Int.fib_add (n-1) x, Int.fib_add n x, ←Int.fib_succ_mul_fib_pred_sub_fib_sq, f, e]
  ring

theorem expands (n : ℤ) (p : List Pair) :
    ((expand p).map (evalTerm n)).sum = ((endpoints p).map (factor n)).prod := by
  induction p with
  | nil => simp [expand,evalTerm,endpoints]
  | cons a p ih =>
    have A : evalTerm n ∘ left a = fun v => factor n 0 * factor n (offset a) * evalTerm n v := by
      funext v
      simp only [Function.comp_apply,evalTerm,left,List.map_cons,List.prod_cons]
      ring
    have B : evalTerm n ∘ right a = fun v => coeff n a * evalTerm n v := by
      funext v
      simp only [Function.comp_apply,evalTerm,right,List.map_cons,List.prod_cons]
      ring
    have mul (k : ℤ) : ((expand p).map (fun v => k * evalTerm n v)).sum =
        k * ((expand p).map (evalTerm n)).sum := by
      generalize expand p = u
      induction u with
      | nil => simp
      | cons a u h => simp only [List.map_cons,List.sum_cons,mul_add,h]
    rw [expand,List.map_append,List.sum_append,List.map_map,List.map_map,A,B,mul,mul,ih,
      ←add_mul, show factor n 0 * factor n (offset a) + coeff n a =
      factor n a.1 * factor n a.2 by simpa [factor,offset,coeff] using (tagiuri n a.1 a.2).symm]
    simp only [endpoints,List.map_cons,List.map_append,List.prod_cons,List.prod_append]
    ring

end
end Tagiuri
