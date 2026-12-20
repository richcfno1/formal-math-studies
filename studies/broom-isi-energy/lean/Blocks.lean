import Arms

/-! The nonzero block eigenvalues are obtained from two explicit
polynomials. The remaining eigenvectors are leaf contrasts. -/
namespace ISI
open Finset Matrix
open scoped Classical
noncomputable section

def cubic (c x : ℝ) :=
  (x^2-5*(6/7)^2)*(x-c) - (30/11)^2*x

def quartic (c x : ℝ) :=
  (x^2-4*(5/6)^2)*(x*(x-c)-(10/7)^2) - (10/7)^2*x*(x-c)

def vec₂ (c x : ℝ) (i : Z) :=
  if i=0 then (30/11)*x else if i=1 then x*(x-c) else (6/7)*(x-c)

def vec₃ (c x : ℝ) (i : Z) :=
  if i=0 then (10/7)^2*x else if i=1 then (10/7)*x*(x-c) else
  if i=2 then x*(x*(x-c)-(10/7)^2) else (5/6)*(x*(x-c)-(10/7)^2)

theorem root₂ (c x : ℝ) (h : cubic c x = 0) : Eigen (block 2 c) (vec₂ c x) x := by
  unfold cubic at h
  intro i
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> norm_num [block,arm,degAt,wt,vec₂] <;> linarith

theorem root₃ (c x : ℝ) (h : quartic c x = 0) : Eigen (block 3 c) (vec₃ c x) x := by
  unfold quartic at h
  intro i
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> norm_num [block,arm,degAt,wt,vec₃] <;> linarith

def contrast (t : ℕ) (j i : Z) : ℝ :=
  if t ≤ i.val ∧ i < j then 1 else if i=j then (t:ℝ)-j.val else 0

theorem contrast_live (t : ℕ) (_p : t=2 ∨ t=3) (j : Z) (h : t < j.val) :
    ∃ i, contrast t j i ≠ 0 := by
  exact ⟨⟨t,by omega⟩,by simp [contrast,Fin.lt_def,h]⟩

set_option maxHeartbeats 3000000 in
theorem contrast_root (t : ℕ) (p : t=2 ∨ t=3) (j : Z) (h : t < j.val) (c : ℝ) :
    Eigen (block t c) (contrast t j) 0 := by
  intro i
  simp only [Fin.sum_univ_succ]
  rcases p with rfl|rfl <;> fin_cases j <;> norm_num at h <;>
    fin_cases i <;> norm_num [contrast,block,arm,degAt,wt]

set_option maxHeartbeats 3000000 in
theorem contrast_orth (t : ℕ) (p : t=2 ∨ t=3) (i j : Z)
    (hi : t < i.val) (hj : t < j.val) (ne : i ≠ j) :
    dot (contrast t i) (contrast t j) = 0 := by
  unfold dot
  simp only [Fin.sum_univ_succ]
  rcases p with rfl|rfl <;> fin_cases i <;> norm_num at hi <;>
    fin_cases j <;> first | contradiction | norm_num [contrast] at hj ⊢

def poly (t : ℕ) (c : ℝ) := if t=2 then cubic c else quartic c
def vect (t : ℕ) (c : ℝ) := if t=2 then vec₂ c else vec₃ c

structure Cert (t : ℕ) (c : ℝ) where
  val : Z → ℝ
  root : ∀ i : Z, i.val ≤ t → poly t c (val i) = 0
  zero : ∀ i : Z, val i = 0 ↔ t < i.val
  diff : ∀ i j : Z, i ≠ j → val i = val j → t < i.val ∧ t < j.val

theorem basis_eigen (t : ℕ) (p : t=2 ∨ t=3) (c : ℝ) (r : Cert t c) (k : Z) : Eigen (block t c)
    (if t < k.val then contrast t k else vect t c (r.val k)) (r.val k) := by
  by_cases l : t < k.val
  · simp only [l,↓reduceIte,(r.zero k).mpr l]
    exact contrast_root t p k l c
  · simp only [l,↓reduceIte]
    have z := r.root k (by omega)
    rcases p with rfl|rfl
    · exact root₂ c _ z
    · exact root₃ c _ z

def basis (t : ℕ) (p : t=2 ∨ t=3) (c : ℝ) (r : Cert t c) : Frame t c where
  list := r.val
  vec j := if t < j.val then contrast t j else vect t c (r.val j)
  eigen := basis_eigen t p c r
  nonzero := by
    intro j
    by_cases l : t < j.val
    · simp only [l,↓reduceIte]
      exact contrast_live t p j l
    · have m : r.val j ≠ 0 := fun z => l ((r.zero j).mp z)
      refine ⟨0,?_⟩
      rcases p with rfl|rfl <;> simp [l,vect,vec₂,vec₃,m]
  ortho := by
    intro i j ne
    by_cases e : r.val i=r.val j
    · obtain ⟨a,b⟩ := r.diff i j ne e
      simp only [a,b,↓reduceIte]
      exact contrast_orth t p i j a b ne
    exact unequal (block_symm t c) (basis_eigen t p c r i) (basis_eigen t p c r j) e

end
end ISI
