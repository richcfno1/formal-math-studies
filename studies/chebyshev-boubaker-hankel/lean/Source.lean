import Diagonal
import Tail
namespace Boubaker
noncomputable section
open PowerSeries Matrix

variable {R : Type*} [CommRing R]

def g (r s : R) := (1+C r*X+C s*X^2) * inv (1+X^2)
def f : PowerSeries R := X*inv (1+X^2)
def B (r s : R) := arr (g r s) f
def q : PowerSeries R := X*tail 0 1
def p (r s : R) := (1+q^2)*inv (1+C r*q+C s*q^2)
def D (r s : R) : PowerSeries R :=
  mk fun n => ∑ k : Fin (n/2+1), (B r s (n+1))⁻¹ ⟨n-k.val,by omega⟩ ⟨k.val,by omega⟩

theorem q_zero : constantCoeff (q : PowerSeries R)=0 := by simp [q]
theorem f_zero : constantCoeff (f : PowerSeries R)=0 := by simp [f]
theorem q_eq : (q : PowerSeries R)=X*(1+q^2) := by
  have h := tailEq (0:R) 1
  simp only [map_zero,map_one,zero_mul,zero_add,one_mul] at h
  unfold q
  linear_combination X*h

theorem subst_inv {F : PowerSeries R} (c : constantCoeff F=0) {A : PowerSeries R}
    (h : constantCoeff A=1) : compose c A * compose c (inv A)=1 := by
  rw [←map_mul,dvdOne h,map_one]

theorem left (r s : R) (n : ℕ) : arr (p r s) q n * B r s n=1 := by
  have l : (1+q^2 : PowerSeries R)*compose q_zero (inv (1+X^2))=1 := by
    have h := subst_inv q_zero (A:=(1+X^2 : PowerSeries R)) (by simp)
    simpa only [map_add,map_one,map_pow,compX] using h
  have t : compose q_zero f=(X : PowerSeries R) := by
    rw [f,map_mul,compX]
    conv => lhs;lhs;rw [q_eq]
    rw [mul_assoc,l,mul_one]
  have u : p r s*compose q_zero (g r s)=1 := by
    rw [p,g,map_mul,map_add,map_add,map_one,map_mul,map_mul,compC,compX,compC,map_pow,compX]
    have y : inv (1+C r*q+C s*q^2)*(1+C r*q+C s*q^2)=1 := leftOne (by simp [q_zero])
    rw [mul_assoc,←mul_assoc (inv _),y,one_mul,l]
  rw [B,multiply _ _ q_zero,u,t,ident]

theorem pair_inv (r s : R) :
    g r s*compose f_zero (p r s)=1 ∧ compose f_zero q=(X : PowerSeries R) := by
  have t (n : ℕ) : arr (g r s*compose f_zero (p r s)) (compose f_zero q) n=
      arr 1 (X : PowerSeries R) n := by
    rw [←multiply,ident]; exact mul_eq_one_comm.mp (left r s n)
  have c (i j : ℕ) : coeff i ((g r s*compose f_zero (p r s))*(compose f_zero q)^j)
      =coeff i (1*(X:PowerSeries R)^j) := by
    exact congrArg (fun A => A ⟨i,by omega⟩ ⟨j,by omega⟩) (t (i+j+1))
  have u : g r s*compose f_zero (p r s)=1 := by
    ext i; simpa using c i 0
  exact ⟨u,by ext i;simpa [u] using c i 1⟩

theorem source (r s : R) : D r s=diag (p r s) q := by
  ext n
  rw [D,coeff_mk,diagEntry,inv_eq_left_inv (left r s _)]

theorem transform (r s : R) : g r s*compose f_zero (D r s) = 1+X^2 := by
  obtain ⟨l,t⟩ := pair_inv r s
  have d : D r s*(1-X*q)=p r s := by
    have y : inv (1-X*q : PowerSeries R)*(1-X*q)=1 := leftOne (by simp)
    have x : p r s*inv (1-X*q)*(1-X*q)=p r s := by rw [mul_assoc,y,mul_one]
    rw [source,diagonalSeries q_zero x];exact x
  rw [←d,map_mul (compose _) ,map_sub,map_one,map_mul,compX,t,←mul_assoc] at l
  have h : (1-f*X : PowerSeries R)*(1+X^2)=1 := by
    rw [f,sub_mul,one_mul]
    have a : inv (1+X^2 : PowerSeries R)*(1+X^2)=1 := leftOne (by simp)
    linear_combination -X^2*a
  have a := congrArg (fun y => y*(1+X^2)) l
  simpa only [mul_assoc (g r s * _),h,mul_one,one_mul] using a
end
end Boubaker
