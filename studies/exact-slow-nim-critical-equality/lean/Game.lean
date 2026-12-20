import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

abbrev Pos (n : ℕ) := Fin n → ℕ
abbrev Pick (n : ℕ) := Finset (Fin n)

def weight (X : Pos n) := ∑ i, X i
def Legal (k : ℕ) (X : Pos n) (D : Pick n) :=
  0<k ∧ D.card=k ∧ ∀ i ∈ D, 0<X i
def after (X : Pos n) (D : Pick n) : Pos n :=
  fun i => if i ∈ D then X i - 1 else X i
def plays (k : ℕ) (X : Pos n) := univ.filter (Legal k X)

variable {k m : ℕ} {X Y : Pos n} {D : Pick n}

@[simp] theorem mem_plays : D∈plays k X ↔ Legal k X D := by simp [plays]
theorem weight_lt (h : Y<X) : weight Y < weight X := by
  obtain ⟨i,t⟩ := not_forall.mp (show ¬∀ i, X i ≤ Y i from h.2)
  exact sum_lt_sum (fun i _ => h.1 i) ⟨i,mem_univ _,lt_of_not_ge t⟩
theorem Legal.weight_eq (h : Legal k X D) : weight (after X D) + k = weight X := by
  have e : ∑ i, (if i∈D then 1 else 0 : ℕ) = k := by
    rw [← sum_filter]
    simp [h.2.1]
  rw [← e,weight,weight,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases u : i∈D
  · have := h.2.2 i u
    simp [after,u]
    omega
  simp [after,u]
theorem Legal.smaller (h : Legal k X D) : weight (after X D) < weight X := by
  have := h.weight_eq
  have := h.1
  omega

def evens (s : Finset ℕ) := s.filter (fun r => r%2=0)
def score (s : Finset ℕ) :=
  if h : (evens s).Nonempty then (evens s).min' h + 1
  else if g : s.Nonempty then s.max' g + 1 else 0

def R (k : ℕ) (X : Pos n) : ℕ :=
  score ((plays k X).attach.image fun D => R k (after X D.val))
termination_by weight X
decreasing_by exact (mem_plays.mp (by exact D.property)).smaller

def CriticalAt (k m : ℕ) (X : Pos n) :=
  R k X=m ∧ ∀ Y : Pos n, Y<X → R k Y ≠ m
def Conjecture1 : Prop :=
  ∀ (n k m : ℕ) (X : Pos n), 0<k → k<n → CriticalAt k m X →
    k*m ≤ weight X ∧ weight X < k*(m+1) ∧ ∀ i, X i ≤ m

def values (k : ℕ) (X : Pos n) :=
  (plays k X).image fun D => R k (after X D)
theorem R_eq : R k X = score (values k X) := by
  rw [R]
  congr 1
  ext a
  simp [values]
theorem mem_values : m∈values k X ↔ ∃ D, Legal k X D ∧ R k (after X D)=m := by
  simp [values]

theorem even_child (h : Legal k X D) (f : R k (after X D)%2=0) :
    R k X%2=1 ∧ R k X ≤ R k (after X D)+1 := by
  have v : R k (after X D)∈evens (values k X) :=
    mem_filter.mpr ⟨mem_values.mpr ⟨D,h,rfl⟩,f⟩
  have p : (evens (values k X)).Nonempty := ⟨_,v⟩
  have g := (mem_filter.mp (min'_mem _ p)).2
  have t := min'_le _ _ v
  rw [R_eq,score,dite_eq_left p]
  omega

theorem all_odd (h : ∀ D, Legal k X D → R k (after X D)%2=1 ∧ R k (after X D)<m) :
    R k X%2=0 ∧ R k X ≤ m := by
  have e : ¬ (evens (values k X)).Nonempty := by
    rintro ⟨r,f⟩
    obtain ⟨u,z⟩ := mem_filter.mp f
    obtain ⟨D,p,rfl⟩ := mem_values.mp u
    have := h D p
    omega
  rw [R_eq,score,dite_eq_right e]
  split
  · rename_i g
    obtain ⟨D,t,a⟩ := mem_values.mp (max'_mem _ g)
    have := h D t
    omega
  simp

theorem odd_child (h : R k X%2=0) (e : Legal k X D) :
    R k (after X D)%2=1 ∧ R k (after X D)<R k X := by
  have f : ¬ (evens (values k X)).Nonempty := by
    rintro ⟨a,m⟩
    obtain ⟨v,q⟩ := mem_filter.mp m
    obtain ⟨A,t,rfl⟩ := mem_values.mp v
    have := even_child t q
    omega
  have v : R k (after X D) ∈ values k X := mem_values.mpr ⟨_,e,rfl⟩
  have g : (values k X).Nonempty := ⟨_,v⟩
  have u := le_max' _ _ v
  have z : R k (after X D)%2≠0 := fun t => f ⟨_,mem_filter.mpr ⟨v,t⟩⟩
  rw [R_eq (X:=X),score,dite_eq_right f,dite_eq_left g]
  omega

theorem optimal (h : (plays k X).Nonempty) :
    ∃ D, Legal k X D ∧ R k X=R k (after X D)+1 := by
  rw [R_eq,score]
  split
  · rename_i g
    obtain ⟨D,t,e⟩ := mem_values.mp (mem_filter.mp (min'_mem _ g)).1
    exact ⟨D,t,congrArg (·+1) e.symm⟩
  obtain ⟨D,m⟩ := h
  have e : (values k X).Nonempty := ⟨_,mem_values.mpr ⟨D,mem_plays.mp m,rfl⟩⟩
  rw [dite_eq_left e]
  obtain ⟨A,u,z⟩ := mem_values.mp (max'_mem _ e)
  exact ⟨A,u,congrArg (·+1) z.symm⟩

theorem terminal (h : ¬ (plays k X).Nonempty) : R k X=0 := by
  simpa using (all_odd (k:=k) (X:=X) (m:=0)
    (fun D t => False.elim (h ⟨D,mem_plays.mpr t⟩))).2

theorem weight_lower (k : ℕ) (X : Pos n) : k*R k X ≤ weight X := by
  induction X using (measure weight).wf.induction with
  | h X ih =>
    by_cases e : (plays k X).Nonempty
    · obtain ⟨D,m,g⟩ := optimal e
      have := ih _ m.smaller
      rw [g,Nat.mul_add,Nat.mul_one,← m.weight_eq]
      omega
    rw [terminal e,mul_zero]
    exact Nat.zero_le _

end
end Critical
