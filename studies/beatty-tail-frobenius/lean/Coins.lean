import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


def coin (a : ℝ) (i : ℕ) : ℤ := ⌊(i:ℝ)*a⌋
def InTail (a : ℝ) (n : ℕ) (x : ℤ) := ∃ i : ℕ, n≤ i ∧ x=coin a i

/-- Nonnegative integer combinations. Repetition is unrestricted. -/
def Can (a : ℝ) (n : ℕ) (x : ℤ) :=
  ∃ l : List ℤ, (∀ z ∈ l, InTail a n z) ∧ l.sum=x

def Gap (a : ℝ) (n : ℕ) := {x : ℤ | ¬Can a n x}
def G (a : ℝ) (n : ℕ) : ℤ := sSup (Gap a n)

/-- At most p summands, with successive values separated by at least d. -/
def Sparse (a : ℝ) (n p : ℕ) (d x : ℤ) :=
  ∃ l : List ℤ, (∀ z ∈ l, InTail a n z) ∧ l.sum=x ∧ l.length≤p ∧
    l.Pairwise (fun u v => u+d≤v)

def defect (a : ℝ) (x : ℤ) (r : ℝ) := ∃ i : ℤ, r=i*a-x

theorem defect.add (h : defect a x r) (g : defect a y t) : defect a (x+y) (r+t) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,by push_cast;ring⟩

theorem defect.sub (h : defect a x r) (g : defect a y t) : defect a (x-y) (r-t) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i-j,by push_cast;ring⟩

theorem defect.scale (h : defect a x r) (z : ℤ) : defect a (z*x) (z*r) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨z*i,by push_cast;ring⟩

theorem defect.le (ha : 0<a) (h : defect a x r) (g : defect a x t)
    (hr : r<a) (ht : 0≤t) : r≤t := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  by_cases hi : i≤j
  · have : (i:ℝ)≤j := by exact_mod_cast hi
    nlinarith
  have : (j:ℝ)+1≤ i := by exact_mod_cast (show j+1≤ i by omega)
  nlinarith

theorem residue (ha : 0<a) (x : ℤ) : ∃ r, defect a x r ∧ 0≤r ∧ r<a := by
  let i := ⌈(x:ℝ)/a⌉
  have h1 : (x:ℝ)≤ i*a := (div_le_iff₀ ha).mp (Int.le_ceil _)
  have h2 : ((i:ℝ)-1)*a<x := (lt_div_iff₀ ha).mp
    (by unfold i;linarith [Int.ceil_lt_add_one ((x:ℝ)/a)])
  exact ⟨_,⟨i,rfl⟩,by linarith,by linarith⟩

theorem coin_bounds (a : ℝ) (i : ℕ) :
    (coin a i:ℝ)≤ i*a ∧ (i:ℝ)*a<(coin a i:ℝ)+1 :=
  ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem coin_ge (ha : 1≤a) (i : ℕ) : (i:ℤ)≤coin a i := by
  apply Int.le_floor.mpr
  push_cast
  nlinarith

theorem InTail.lower (ha : 1≤a) (h : InTail a n x) : coin a n≤x := by
  obtain ⟨i,hi,rfl⟩ := h
  apply Int.floor_le_floor
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by linarith)

theorem InTail.res (h : InTail a n x) : ∃ r, defect a x r ∧ 0≤r ∧ r<1 := by
  obtain ⟨i,_,rfl⟩ := h
  obtain ⟨hl,hu⟩ := coin_bounds a i
  exact ⟨_,⟨i,rfl⟩,by push_cast;linarith,by push_cast;linarith⟩

theorem tail_iff (ha : 1≤a) : InTail a n x ↔
    coin a n≤x ∧ ∃ r, defect a x r ∧ 0≤r ∧ r<1 := by
  refine ⟨fun h => ⟨InTail.lower ha h,h.res⟩,?_⟩
  rintro ⟨hx,_,⟨i,rfl⟩,hl,hu⟩
  have h : (n:ℤ)≤ i := by
    by_contra! hh
    have hi : (i:ℝ)+1≤n := by exact_mod_cast hh
    have hg : (coin a n:ℝ)≤x := by exact_mod_cast hx
    nlinarith [(coin_bounds a n).2]
  refine ⟨i.toNat,by omega,Eq.symm (Int.floor_eq_iff.mpr ?_)⟩
  have he : (i.toNat:ℝ)=(i:ℝ) := by exact_mod_cast (show (i.toNat:ℤ)=i by omega)
  rw [he]
  constructor <;> linarith

theorem sum_lower (ha : 1≤a) {l : List ℤ} (h : ∀ z ∈ l, InTail a n z) :
    (l.length:ℤ)*coin a n≤l.sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [InTail.lower ha h.1,ih h.2]

theorem Sparse.can {d : ℤ} (h : Sparse a n p d x) : Can a n x := by
  obtain ⟨l,h,hx,_⟩ := h
  exact ⟨l,h,hx⟩

end Beatty
