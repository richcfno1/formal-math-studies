import Journal
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (r : R)

theorem cancelOne {u v : PowerSeries R} (h : constantCoeff u=1) (e : v*u=0) : v=0 := by
  rw [←mul_one v,←dvdOne h,←mul_assoc,e,zero_mul]

def alt (W : PowerSeries R) : Prop :=
    W*(1+C (r+1)*X*W+C r*X)=1+C (r+1)*X*W

theorem alternating : alt r (U r) := by
  have e := (mainJac r).2
  unfold alt U
  simp only [map_neg,map_mul,map_add,map_one,map_ofNat] at e ⊢
  linear_combination -C r*X*e

theorem altUnique (W : PowerSeries R) (e : alt r W) : W=U r := by
  have d := alternating r
  unfold alt at e d
  apply sub_eq_zero.mp
  apply cancelOne (u:=1+C r*X+C (r+1)*X*(W+U r)-C (r+1)*X) (by simp)
  linear_combination e - d

def periodic (p : R) (W : PowerSeries R) : Prop :=
    W*(1+C (2*p)*X-C (p*(p-1))*X^2*W)=1

theorem periodicEq (p : R) : periodic p (Z (p-1)) := by
  have e := (auxJac (p-1)).2
  rw [sub_add_cancel] at e
  unfold periodic
  rw [mul_comm p (p-1)]
  simp only [map_neg] at e
  linear_combination e

theorem perUnique (p : R) (W : PowerSeries R) (e : periodic p W) : W=Z (p-1) := by
  have d := periodicEq p
  unfold periodic at e d
  apply sub_eq_zero.mp
  apply cancelOne (u:=1+C (2*p)*X-C (p*(p-1))*X^2*(W+Z (p-1))) (by simp)
  linear_combination e - d

theorem primarySeries (F W : PowerSeries R) (e : alt r W) (d : F*direct W=1) :
    F=original r := by
  rw [source,diagOriginal,←altUnique _ _ e]
  exact inverseUnique (by simp [direct]) (mul_comm _ _ |>.trans d)

theorem conjugateSeries (p : R) (F W : PowerSeries R)
    (e : periodic p W) (d : F*twist (p-1) W=1) : F=displayed p := by
  have q : displayed p=diag (inv (1+X)) (K (p-1)) := by
    simpa only [sub_add_cancel] using (parameter (p-1)).trans (actual (p-1))
  rw [perUnique _ _ e] at d
  rw [q]
  symm
  apply diagonalSeries (kZero _)
  have eq : 1-X*K (p-1)=twist (p-1) (Z (p-1))*inv (1+X) := by
    have ex : (1-X*K (p-1))*(1+X)=twist (p-1) (Z (p-1)) := by
      rw [sub_mul,mul_assoc X,kMul,J,twist]
      ring
    rw [←ex,mul_assoc,dvdOne (by simp),mul_one]
  rw [eq,←mul_assoc,d,one_mul]

end InvPascal
