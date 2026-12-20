import Energy

/-! The matrix is built directly from the clique, path and pendant edges.
Both witnesses have five arms of seven vertices each. -/
namespace ISI
open Finset Matrix
open scoped Classical
noncomputable section

abbrev Vertex (q a t : ℕ) := Fin q × Fin (a+t)
def arm (t i j : ℕ) : Prop :=
  (i < j ∧ i+1=min j t) ∨ (j < i ∧ j+1=min i t)

def raw (t i j x y : ℕ) := (i=j ∧ arm t x y) ∨ (i≠j ∧ x=0 ∧ y=0)
def adj (q a t : ℕ) (x y : Vertex q a t) : Prop := raw t x.1.val y.1.val x.2.val y.2.val

theorem symm (q a t : ℕ) (x y : Vertex q a t) :
    adj q a t x y ↔ adj q a t y x := by unfold adj raw arm; omega

theorem loop (q a t : ℕ) (x : Vertex q a t) : ¬ adj q a t x x := by simp [adj,raw,arm]

def deg (q a t : ℕ) (x : Vertex q a t) : ℝ :=
  ∑ y : Vertex q a t, if adj q a t x y then 1 else 0

def wt (a b : ℝ) := a*b/(a+b)
def mat (q a t : ℕ) : Matrix (Vertex q a t) (Vertex q a t) ℝ :=
  Matrix.of fun x y => if adj q a t x y then wt (deg q a t x) (deg q a t y) else 0
def energy (q a t : ℕ) := value (mat q a t)

abbrev U := Fin 5
abbrev Z := Fin 7
abbrev V := U × Z
def size (t : ℕ) (x : V) : ℝ :=
  ∑ y : V, if raw t x.1.val y.1.val x.2.val y.2.val then 1 else 0

def degAt (t : ℕ) (y : Z) : ℝ :=
  if y.val=0 then 5 else if y.val+1=t then 8-(t:ℝ) else if y.val<t then 2 else 1

set_option maxHeartbeats 2000000 in
theorem count (t : ℕ) (p : t=2 ∨ t=3) (x : V) : size t x = degAt t x.2 := by
  obtain ⟨i,y⟩ := x
  unfold size
  rw [Fintype.sum_prod_type]
  have row (j : U) :
      (∑ z : Z, if raw t i.val j.val y.val z.val then (1:ℝ) else 0)
      = (if y.val=0 then 1 else 0) +
        (if i=j then degAt t y - (if y.val=0 then 5 else 0) else 0) := by
    simp only [Fin.sum_univ_succ]
    by_cases e : i=j <;> rcases p with rfl|rfl <;> fin_cases y <;>
      norm_num [raw,arm,degAt,e,Fin.val_inj]
  simp_rw [row]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,↓reduceIte]
  split <;> norm_num

def block (t : ℕ) (c : ℝ) : Matrix Z Z ℝ :=
  Matrix.of fun y z =>
    (if arm t y.val z.val then wt (degAt t y) (degAt t z) else 0) +
      (if y.val=0 ∧ z.val=0 then c else 0)

theorem block_symm (t : ℕ) (c : ℝ) (y z : Z) : block t c y z = block t c z y := by
  have e : arm t y.val z.val ↔ arm t z.val y.val := by unfold arm;omega
  have f : wt (degAt t y) (degAt t z) = wt (degAt t z) (degAt t y) := by
    unfold wt; rw [mul_comm,add_comm]
  simp only [block,of_apply,e,f,and_comm]

def full (t : ℕ) : Matrix V V ℝ :=
  Matrix.of fun x y =>
    (if x.1=y.1 then block t 0 x.2 y.2 else 0) +
    (if x.1 ≠ y.1 ∧ x.2=0 ∧ y.2=0 then 5/2 else 0)

theorem weights (t : ℕ) (p : t=2 ∨ t=3) (x y : V) :
    (if raw t x.1.val y.1.val x.2.val y.2.val
      then wt (size t x) (size t y) else 0) = full t x y := by
  rw [count t p,count t p]
  simp only [raw,Fin.val_inj]
  by_cases h : x.1=y.1
  · simp [full,block,h]
  by_cases l : x.2=0
  · by_cases r : y.2=0
    · norm_num [full,degAt,h,l,r,wt,Fin.val_inj]
    · simp [full,h,r]
  · simp [full,h,l]

theorem actual₂ : mat 5 5 2 = full 2 := by
  ext x y
  exact weights 2 (Or.inl rfl) x y

theorem actual₃ : mat 5 4 3 = full 3 := by
  ext x y
  exact weights 3 (Or.inr rfl) x y

end
end ISI
