import Jacobi
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

def path (c b : R) : ℕ → R
  | 0 => 1
  | 1 => c
  | n+2 => c * path c b (n+1) + b * ∑ i ∈ (range (n+1)).attach,
      path c b i.val * path c b (n-i.val)
termination_by n => n
decreasing_by
  all_goals
    first | omega | have h := mem_range.mp i.property;omega

def tail (c b : R) := mk (path c b)

theorem tailEq (c b : R) : tail c b =
    1+X*(C c*tail c b+C b*(X*tail c b*tail c b)) := by
  ext i
  rw [mul_assoc X]
  match i with
  | 0 => simp [tail,path]
  | 1 => simp [tail,path]
  | n+2 =>
    simp only [map_add,coeff_succ_X_mul,coeff_C_mul,coeff_one,Nat.succ_ne_zero,↓reduceIte,zero_add]
    simp only [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,tail,coeff_mk]
    rw [path]
    simp only [sum_attach (range (n+1)) (fun j => path c b j * path c b (n-j))]

theorem selfJac (c b : R) : Jacobi (tail c b) (tail c b) c c b :=
  ⟨(tailEq c b).trans (by ring),tailEq c b⟩

def V (r : R) := tail (-(2*r+1)) (r*(r+1))
def U (r : R) := 1-C r*X*V r

theorem mainJac (r : R) : Jacobi (U r) (V r) (-r) (-(2*r+1)) (r*(r+1)) := by
  have e := (selfJac (-(2*r+1)) (r*(r+1))).2
  apply And.intro _ e
  unfold U
  unfold V
  simp only [map_neg,map_mul,map_add,map_one,map_ofNat] at e ⊢
  linear_combination -C r*X*e

def Z (r : R) := tail (-(2*(r+1))) (r*(r+1))

theorem auxJac (r : R) : Jacobi (Z r) (Z r) (-(2*(r+1))) (-(2*(r+1))) (r*(r+1)) :=
  selfJac _ _

end InvPascal
