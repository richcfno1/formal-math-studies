import Companion
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

open Matrix
variable (r : R)

def total (M : ∀ n, Matrix (Fin n) (Fin n) R) : PowerSeries R :=
  mk fun n => ∑ k : Fin (n/2+1), M (n+1) ⟨n-k.val,by omega⟩ ⟨k.val,by omega⟩

theorem total_arr (g f : PowerSeries R) : total (arr g f)=diag g f := by
  ext n
  rw [total,coeff_mk,diagEntry]

def original := total (fun n => (T r n)⁻¹)
def conjugated := total (fun n => (bin n)⁻¹ * (T r n)⁻¹ * bin n)
def displayed := total (fun n => (A r n)⁻¹)

theorem source : original r = diag (1-h r) (h r) := by
  unfold original
  simp only [inv_eq_left_inv (Tleft r _)]
  exact total_arr _ _

theorem actual : conjugated r = diag (inv (1+X)) (K r) := by
  unfold conjugated
  have e (n : ℕ) : (bin n)⁻¹ = S (0:R) n := by rw [←binEq,inv_eq_left_inv (Tleft _ _)]
  simp only [e,inv_eq_left_inv (Tleft r _),←yConjugate]
  exact total_arr _ _

theorem parameter : displayed (r+1)=conjugated r := by
  rw [actual]
  unfold displayed
  simp only [inv_eq_left_inv (yLeft r _)]
  exact total_arr _ _

theorem conjecture (n : ℕ) : hankel (original r) n =
    r^(n.choose 2)*(r+1)^((n*n+1)/2)*coeff n (out r) := by
  rw [source]
  exact primary r n

theorem shiftedConjecture (n : ℕ) : hankel (conjugated r) n =
    r^(n.choose 2)*(r+1)^(2*((n-1)*(n-1)/4))*coeff n (out r) := by
  rw [actual]
  exact ySeries r n

def companionOut (p : R) := (1+X-C (p+1)*X^2-C (p-1)*X^3) *
    inv (1-C (2*(p+1))*X^2+C ((p-1)^2)*X^4)

def prediction (p : R) (n : ℕ) :=
    (p-1)^(n.choose 2)*p^(2*((n-1)*(n-1)/4))*coeff n (companionOut p)

theorem adjust (p : R) (n : ℕ) : prediction p n = other (p-1) n := by
  simp only [prediction,companionOut,other,sub_add_cancel,out,num,den,inv,
    show p-1+2=p+1 by ring]

theorem companionConjecture (p : R) (n : ℕ) : hankel (displayed p) n = prediction p n := by
  rw [adjust,←ySeries,←actual,←parameter,sub_add_cancel]

theorem actualConjecture (n : ℕ) : hankel (conjugated r) n = prediction (r+1) n := by
  rw [←parameter,companionConjecture]

theorem discrepancy : hankel (conjugated r) 2 - prediction r 2 = 2*r+1 := by
  rw [shiftedConjecture,adjust,other,rational,rational]
  norm_num [E]
  ring

theorem exampleOne : hankel (conjugated (1:ℤ)) 2 = 3 ∧ prediction (1:ℤ) 2 = 0 := by
  rw [shiftedConjecture,adjust,other,rational,rational]
  norm_num [E]

end InvPascal
