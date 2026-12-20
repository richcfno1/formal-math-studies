import Dual

open Finset
namespace CatalanHankel
variable {R : Type*} [CommRing R]

open Matrix

def entry (d : ℕ → R) (i j : ℕ) : R :=
  (if i = j then d j else 0) + (if i = j+1 then 1 else 0) + (if i+1 = j then 1 else 0)

def tri (d : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  of fun i j => entry d i.val j.val

def hankel (a : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  of fun i j => a (i.val + j.val)

variable (A B : R)

def diagT : ℕ → R
  | 0 => 0
  | 1 => 3-A
  | _+2 => 2+B

def lower (N : ℕ) : Matrix (Fin N) (Fin N) R := of fun i j => row A B i.val j.val

theorem determinant_lower (N : ℕ) : (lower A B N).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [lower,row_edge]
  intro i j h
  exact row_low A B (show i.val < j.val from h)

theorem eval_range (N m r : ℕ) (h : m < N) :
    (∑ k ∈ range N, row A B m k * entry (diagT A B) k r) = dual A B m r := by
  have e : ∀ s, (if s < N then row A B m s else 0) = row A B m s := by
    intro s
    split
    · rfl
    · exact (row_low A B (by omega)).symm
  have f : ∀ s v, (if s < N then row A B m s * v else 0) = row A B m s * v := by
    intro s v
    split
    · rfl
    · rw [row_low A B (show m < s by omega),zero_mul]
  rcases r with _ | (_ | r)
  all_goals
    simp [entry,dual, mul_add,mul_ite,sum_add_distrib,sum_ite_eq',e,f]
    simp [diagT]
  all_goals ring

theorem decompose (N : ℕ) (m r : Fin N) :
    (lower A B N * tri (diagT A B) N) m r = dual A B m.val r.val := by
  rw [Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range (fun k => row A B m.val k * entry (diagT A B) k r.val) N).trans
    (eval_range A B N m.val r.val m.isLt)

theorem short_pairing (N m n : ℕ) (hm : m < N) :
    pairing A B N m n = transform (seed A B) (m+n) := by
  have e : N ≤ N+n+3 := by omega
  rw [← pairing_hankel A B (N+n) m n (by omega)]
  unfold pairing
  rw [← sum_range_add_sum_Ico _ e,sum_eq_zero (s := Ico N (N+n+3)), add_zero]
  intro r hr
  rw [row_low A B (show m < r by have := mem_Ico.mp hr; omega),zero_mul]

theorem factorization (N : ℕ) :
    hankel (transform (seed A B)) N =
      lower A B N * (lower A B N * tri (diagT A B) N)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel,of_apply,transpose_apply,CatalanHankel.decompose]
  rw [← short_pairing A B N i.val j.val i.isLt]
  exact (Fin.sum_univ_eq_sum_range (fun k => row A B i.val k * dual A B j.val k) N).symm

theorem determinant (N : ℕ) :
    (hankel (transform (seed A B)) N).det = (tri (diagT A B) N).det := by
  rw [factorization,det_mul,det_transpose,det_mul,determinant_lower,one_mul,one_mul]

end CatalanHankel
