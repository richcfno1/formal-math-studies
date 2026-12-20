import Common
open Finset PowerSeries
noncomputable section
namespace InvPascal
variable {R : Type*} [CommRing R]

variable (F D : PowerSeries R)

def block (i j : ℕ) := ∑ k ∈ range (i+1), coeff (k+j) F * coeff (i-k) D

def cross (i j : ℕ) := ∑ k ∈ range (j+1), block F D i k * coeff (j-k) D

theorem prodCoef (n : ℕ) : coeff n (F*D) = ∑ i ∈ range (n+1), coeff i F * coeff (n-i) D := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem zeroCol (h : F*D=1) (i : ℕ) :
    block F D i 0 = if i=0 then 1 else 0 := by
  simp only [block,Nat.add_zero,←prodCoef,h,coeff_one]

theorem blockStep (i j : ℕ) :
    block F D (i+1) j = block F D i (j+1) + coeff j F * coeff (i+1) D := by
  rw [block,block,sum_range_succ']
  simp [Nat.add_right_comm _ 1,Nat.add_assoc]

theorem crossCol (h : F*D=1) (hd : coeff 0 D=1) (i : ℕ) :
    cross F D i 0 = if i=0 then 1 else 0 := by
  simp [cross,zeroCol _ _ h,hd]

theorem crossRow (h : F*D=1) (hd : coeff 0 D=1) (j : ℕ) :
    cross F D 0 j = if j=0 then 1 else 0 := by
  simp [cross,block,hd,←prodCoef,h,coeff_one]

theorem step (h : F*D=1) (i j : ℕ) :
    cross F D (i+1) (j+1) =
    cross F D (i+2) j - (if j=0 then 1 else 0)*coeff (i+2) D := by
  rw [cross,cross,sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,zeroCol _ _ h,Nat.succ_ne_zero,↓reduceIte,zero_mul,add_zero]
  have e : (if j=0 then (1:R) else 0) = coeff j (F*D) := by rw [h,coeff_one]
  rw [e,prodCoef,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [blockStep F D (i+1)]
  ring

theorem interior (h : F*D=1) (hd : coeff 0 D=1) (i j : ℕ) :
    cross F D (i+1) (j+1) = -coeff (i+j+2) D := by
  induction j generalizing i with
  | zero => simp [step _ _ h,crossCol _ _ h hd]
  | succ j ih =>
    rw [step _ _ h,ih (i+1)]
    simp [show i+1+j=i+(j+1) by omega]

end InvPascal
