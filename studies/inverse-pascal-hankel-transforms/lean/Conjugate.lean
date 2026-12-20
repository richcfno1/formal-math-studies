import Original
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)

def bin (n : ℕ) : Matrix (Fin n) (Fin n) R := arr (inv (1-X)) (X*inv (1-X)) n

theorem binEq (n : ℕ) : T (0:R) n = bin n := by simp [T,bin]

def A (p : R) (n : ℕ) :=
  arr ((1+X)*inv (1-C p*X^2)) (X*(1+C p*X)*inv (1-C p*X^2)) n

theorem compInv {f g : PowerSeries R} (z : constantCoeff f=0) (h : constantCoeff g=1) :
    compose z g * compose z (inv g) = 1 := by
  rw [←map_mul,dvdOne h,map_one]

theorem binShift (g : PowerSeries R) (h : (1-X)*g=1) : 1+X*g=g := by
  linear_combination -h

theorem conjugate (n : ℕ) : T r n * bin n = bin n * A (r+1) n := by
  let g : PowerSeries R := inv (1-X)
  let t := X*g
  let f := X*(1+C r*X)*g
  have hg : (1-X)*g=1 := dvdOne (by simp)
  have ht : constantCoeff t=0 := by simp [t]
  have hf : constantCoeff f=0 := by simp [f]
  have a : 1+t=g := binShift _ hg
  have b : 1-C (r+1)*t^2=(1-f)*g := by
    rw [map_add,map_one]
    unfold f t
    linear_combination -(1-X*g)*hg
  have c : t*(1+C (r+1)*t)=f*g := by
    rw [map_add,map_one]
    unfold t f
    linear_combination -(X*g)*hg
  let q := compose ht (inv (1-C (r+1)*X^2))
  let p := compose hf (inv (1-X))
  have e : (1-f)*p=1 := by
    have e := compInv (g:=1-X) hf (by simp)
    simpa only [map_sub,map_one,compX] using e
  have d : (1-f)*g*q=1 := by
    have d := compInv (g:=1-C (r+1)*X^2) ht (by simp)
    rw [map_sub,map_one,map_mul (compose _),compC,map_pow,compX,b] at d
    exact d
  have pq : g*q=p := by
    rw [mul_assoc] at d
    rw [inverseUnique (by simp [hf]) d,← inverseUnique (by simp [hf]) e]
  change arr g f n * arr g t n = arr g t n * A (r+1) n
  rw [A,multiply _ _ hf,multiply _ _ ht]
  have u : compose hf t=f*p := by rw [show t=X*g by rfl,map_mul,compX]
  rw [u,map_mul (compose ht),map_add (compose ht),map_one (compose ht),compX,map_mul (compose ht),map_mul (compose ht),map_add (compose ht),map_one (compose ht),map_mul (compose ht),compC,compX]
  change arr (g*p) (f*p) n = arr (g*((1+t)*q)) (t*(1+C (r+1)*t)*q) n
  rw [a,c,mul_assoc f,pq]

end InvPascal
