import Common
open Finset Polynomial
noncomputable section
namespace Jacob

abbrev Func := ℚ[X] →ₗ[ℚ] ℚ

def linear (seq : ℕ → ℚ) : Func := lsum fun i => seq i • LinearMap.id

theorem mono (s : ℕ → ℚ) (i : ℕ) : linear s (X^i) = s i := by
  rw [linear,lsum_apply,← monomial_one_right_eq_X_pow,sum_monomial_index]
  · simp
  · simp

def bin (i j : ℕ) : ℚ := i.choose j
def cb (i : ℕ) := bin (2*i) i

theorem advance (i j : ℕ) : bin (i+1) (j+1) = bin i j + bin i (j+1) := by
  simp [bin,Nat.choose_succ_succ]

theorem mirror {n i j : ℕ} (h : n = i+j) : bin n i = bin n j :=
  congrArg Nat.cast (Nat.choose_symm_of_eq_add h)

theorem next (j : ℕ) : cb (j+1) = 2*bin (2*j) j + 2*bin (2*j) (j+1) := by
  rw [cb,show 2*(j+1)=2*j+1+1 by omega,advance,mirror (n:=2*j+1) (i:=j) (j:=j+1) (by omega),advance]
  ring

theorem block (i : ℕ) : cb (i+4)-3*cb (i+3)=2*pas (i+1+3) (i+1) := by
  change cb (i+3+1)-3*cb (i+3)=2*bin (i+1+3+(i+1)) (i+1+3)
  rw [next,cb,show 2*(i+3)=2*i+5+1 by omega,advance,advance (2*i+5) (i+3),
    mirror (n:=2*i+5) (i:=i+2) (j:=i+3) (by omega),show i+1+3+(i+1)=2*i+5 by omega]
  ring

def W : ℚ[X] := X^4 - C 3 * X^3
def lam := linear cb
def tail (i : ℕ) : Func := lam.comp (LinearMap.mul ℚ ℚ[X] (X^i))
def accum (i : ℕ) := ∑ j ∈ range i, cb j
def nu := linear accum

theorem lm (i : ℕ) : lam (X^i) = cb i := mono _ _
theorem nm (i : ℕ) : nu (X^i) = accum i := mono _ _

theorem cscale (f : Func) (a : ℚ) (p : ℚ[X]) : f (C a*p) = a*f p := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

theorem wmul (i : ℕ) : X^i*W = X^(i+4) - C 3*X^(i+3) := by
  rw [W,mul_sub,mul_left_comm (X^i) (C 3),←pow_add,←pow_add]

theorem lamW (i : ℕ) : lam (X^i*W) = 2*(part (i+1)-part i) := by
  rw [wmul,map_sub,cscale,lm,lm,block,part,part,sum_range_succ]
  ring

theorem nuW (i : ℕ) : nu (X^i*W) = 2*part i := by
  rw [wmul,map_sub,cscale,nm,nm]
  induction i with
  | zero => norm_num [accum,part,cb,pas,bin,sum_range_succ,Nat.choose]
  | succ i ih =>
    have hp (j : ℕ) : accum (j+1) = accum j + cb j := sum_range_succ _ _
    rw [show i+1+4=i+4+1 by omega,show i+1+3=i+3+1 by omega,hp,hp (i+3),
      part,sum_range_succ,←part]
    linear_combination ih + block i - hp (i+3)

end Jacob
