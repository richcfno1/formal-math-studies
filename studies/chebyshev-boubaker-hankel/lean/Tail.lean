import Common
open Finset PowerSeries
noncomputable section
namespace Boubaker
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

end Boubaker
