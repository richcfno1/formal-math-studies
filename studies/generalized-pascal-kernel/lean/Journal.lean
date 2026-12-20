import Riordan
import Kernel
open Finset Polynomial
noncomputable section
namespace Barry
variable {R : Type*} [CommRing R]

variable (a b : R)

def rhs (n : ℕ) := a ^ ((n+1).choose 2) * (a+b)^n * (a+2*b)^(n.choose 2)

theorem increment (n : ℕ) : prod (parameter a) (a^2) b (n+1) =
    a^(n+1) * (a+b) * (a+2*b)^n := by
  unfold prod
  rw [prod_range_succ',parameter]
  simp only [parameter,prod_const,card_range]
  rw [show a^2+b*(2*a)=a*(a+2*b) by ring,mul_pow,pow_succ]
  ring

theorem formula (n : ℕ) :
    (∏ k ∈ range n, prod (parameter a) (a^2) b (k+1)) = rhs a b n := by
  induction n with
  | zero => simp [rhs]
  | succ n ih =>
    rw [prod_range_succ,ih,increment,rhs,rhs,
      show (n+1+1).choose 2=(n+1).choose 2+(n+1) by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm],
      pow_add,pow_succ (a+b)]
    rw [show (n+1).choose 2=n.choose 2+n by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm],
      pow_add (a+2*b)]
    ring

def source (n : ℕ) (K : R[X][X]) :=
    (C X-X)*K = numerator (journalRow a b) n

theorem uniqueSource (n : ℕ) : ∃! K, source a b n K := by
  simp only [source,journalRow_eq]
  exact ⟨_,equation _ _ _ _,fun K h => quotientUnique _ _ _ n K h⟩

def D (n : ℕ) := matrixOf n (kernel (parameter a) (a^2) b n)

theorem sourceEq (n : ℕ) (K : R[X][X]) (h : source a b n K) : matrixOf n K = D a b n := by
  unfold source at h
  rw [journalRow_eq] at h
  exact congrArg (matrixOf n) (quotientUnique (parameter a) (a^2) b n K h)

theorem sourceFactor (n : ℕ) : D a b n =
    (leftMat (parameter a) (a^2) b n).transpose * rightMat (a^2) b (parameter a) n :=
  kernelFactor (parameter a) (a^2) b n

theorem conjecture31 (n : ℕ) :
    (D a b n).det = a ^ ((n+1).choose 2) * (a+b)^n * (a+2*b)^(n.choose 2) := by
  rw [sourceFactor,Matrix.det_mul,Matrix.det_transpose,leftDet,one_mul,detRight]
  exact formula a b n

end Barry
