import Bases
open Finset Polynomial
noncomputable section
namespace Jacob

open Matrix

theorem jets (i : ℕ) (h : i < 4) (j : ℕ) : test B i (4+j)=0 := by
  unfold test
  rw [atHigh,wmul]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · simp [F,coeff_X_pow]
  · simp [F,coeff_X_pow]
  · simp [F,coeff_X_pow]
  · simp [F,pow_succ];ring

theorem smallDet : (box 4 (test B)).det = 27 := by
  have tri : (box 4 (test B)).IsLowerTriangular := by
    intro i j hij
    have h : i.val < j.val := hij
    simp only [box,of_apply,test,B,ite_eq_left j.isLt]
    rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with e|e|e <;>
      simp only [e,F,lcoeff_apply,coeff_X_pow] <;> rw [ite_eq_right (by omega)]
  rw [det_of_isLowerTriangular _ tri]
  norm_num [Fin.prod_univ_succ,box,test,B,F]

def diff (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => (if j=i then 1 else 0) - if i.val=j.val+1 then 1 else 0

theorem diffDet (n : ℕ) : (diff n).det = 1 := by
  have tri : (diff n).IsLowerTriangular := by
    intro i j h
    have he : i.val < j.val := h
    simp [diff,show j ≠ i from (Fin.ne_of_gt he),show i.val≠j.val+1 by omega]
  rw [det_of_isLowerTriangular _ tri]
  simp [diff]

theorem inside (n : ℕ) :
    box (n+1) (fun i j => test B (4+i) (4+j)) = (2:ℚ) • (diff n * Hankel part n) := by
  ext i j
  simp only [box,test,atHigh,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    diff,Hankel,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  induction i using Fin.cases with
  | zero =>
    simp [F,nuW]
  | succ i =>
    have e (k : Fin (n+1)) : i.val+1=k.val+1 ↔ k=i.castSucc := by
      simp [Fin.ext_iff,eq_comm]
    simp only [Fin.val_succ,e,sum_ite_eq',mem_univ,↓reduceIte,Fin.val_castSucc]
    rw [show 4+(i.val+1)=i.val+5 by omega,F,tail_apply,←mul_assoc,←pow_add,lamW,
      show i.val+1+j.val=i.val+j.val+1 by omega]

theorem rawDet (n : ℕ) :
    (box (n+5) raw).det = 27*2^(n+1)*(Hankel part n).det := by
  rw [←basisDet,show n+5=4+(n+1) by omega,cut _ 4 (n+1) (fun i hi j _ => jets _ hi _),
    smallDet,inside,det_smul,Fintype.card_fin,det_mul,diffDet,one_mul,mul_assoc]

def lastFive (n : ℕ) := box 5 (fun i j => test P i (n+j))

theorem reduction (n : ℕ) : (lastFive n).det = 108*(-1)^n*(Hankel part n).det := by
  have h : (box n (fun i j => test P (i+5) j)).IsLowerTriangular := by
    intro i j he
    exact highTail he
  have e := lowerFive (test P) n (fun i hi j _ => highTail (i:=i) (j:=n+j) (by omega))
  rw [det_of_isLowerTriangular _ h] at e
  have d (i : Fin n) : test P (i.val+5) i.val=2 := diagonalTail _
  simp only [box,of_apply,d,prod_const,card_univ,Fintype.card_fin] at e
  change (-1:ℚ)^n * (box (n+5) (test P)).det = 2^n * (lastFive n).det at e
  rw [chebDet,rawDet,pow_succ] at e
  apply mul_left_cancel₀ (show (2:ℚ)^n ≠ 0 by positivity)
  rw [←e]
  ring

end Jacob
