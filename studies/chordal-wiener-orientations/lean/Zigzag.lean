import Graph

/-! A non-strong orientation giving the lower bound for the cone.
The four directed distance estimates on each pair of layers are proved
using integer potentials. Existence of directed paths on the base is
essential because an unreachable pair contributes zero. -/
namespace Wiener
open Finset
open scoped Classical

namespace Zig
variable {m : ℕ}

def step (i : Fin m) (a : Bool) (j : Fin m) (b : Bool) : Prop :=
  match a, b with
  | false, false => j.val + 1 = i.val
  | true, true => i.val + 1 = j.val
  | false, true => i.val = 0 ∧ j.val = 0
  | true, false => (i.val = j.val ∧ 0 < i.val) ∨ i.val + 1 = j.val

def dir (m : ℕ) : Rel (Vertex m)
  | none, some _ => True
  | some (i,a), some (j,b) => step i a j b
  | _, _ => False

theorem good (m : ℕ) : Orientation (cone m) (dir m) := by
  constructor
  · intro x y
    rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩
    · simp [cone,dir]
    · simp [cone,dir]
    · simp [cone,dir]
    cases a <;> cases b <;> simp [dir,step,cone,idx,Fin.ext_iff] <;> omega
  · intro x y
    rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩
    · simp [dir]
    · simp [dir]
    · simp [dir]
    cases a <;> cases b <;> simp [dir,step] <;> omega

private theorem rails (i j : Fin m) (h : i.val ≤ j.val) :
    Reach (dir m) (some (j,false)) (some (i,false)) ∧
    Reach (dir m) (some (i,true)) (some (j,true)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
   induction j using Fin.induction with
   | zero =>
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    subst i
    exact ⟨(Walk.refl _).reach,(Walk.refl _).reach⟩
   | succ j ih =>
    by_cases eq : i = j.succ
    · subst i
      exact ⟨(Walk.refl _).reach,(Walk.refl _).reach⟩
    obtain ⟨a,b⟩ := ih (by
      have e1 : j.succ.val = j.val+1 := rfl
      have e2 : j.castSucc.val = j.val := rfl
      omega)
    exact ⟨(Walk.one (show dir (m+1) (some (j.succ,false)) (some (j.castSucc,false))
      from rfl)).reach.trans a, b.trans (Walk.one (show dir (m+1) (some (j.castSucc,true))
      (some (j.succ,true)) from rfl)).reach⟩

theorem connected (hm : 2 ≤ m) (i j : Fin m) (a b : Bool) :
    Reach (dir m) (some (i,a)) (some (j,b)) := by
  let l : Fin m := ⟨0,by omega⟩
  let r : Fin m := ⟨m-1,by omega⟩
  have up := (Walk.one (show dir m (some (l,false)) (some (l,true)) from ⟨rfl,rfl⟩)).reach
  have down := (Walk.one (show dir m (some (r,true)) (some (r,false)) from
    Or.inl ⟨rfl,by change 0 < m-1; omega⟩)).reach
  have L (v : Fin m) := rails l v (Nat.zero_le _)
  have R (v : Fin m) := rails v r (by change v.val ≤ m-1; omega)
  have toStart : Reach (dir m) (some (i,a)) (some (l,false)) := by
    cases a
    · exact (L i).1
    · exact (R i).2.trans (down.trans (L r).1)
  apply toStart.trans
  apply up.trans
  cases b
  · exact (L r).2.trans (down.trans (R j).1)
  · exact (L j).2

def score (i : Fin m) (a : Bool) (j : Fin m) (b : Bool) : ℤ :=
  let x := (i.val : ℤ)
  let y := (j.val : ℤ)
  match a, b with
  | false, false => if x < y then x+y else x-y
  | true, true => if y < x then x+y else y-x
  | false, true => x+y
  | true, false => if x < y then y-x else x-y

private theorem edge (i j t : Fin m) (a b c : Bool) (e : step i a j b) :
    score i a t c ≤ score j b t c + 1 := by
  cases a <;> cases b <;> cases c <;>
    simp only [step,score] at * <;> (try split_ifs) <;> omega

private theorem potential (j : Fin m) (b : Bool) {x : Vertex m} {k : ℕ}
    (walk : Walk (dir m) x (some (j,b)) k) :
    ∀ (i : Fin m) (a : Bool), x = some (i,a) → score i a j b ≤ (k : ℤ) := by
  generalize ht : (some (j,b) : Vertex m) = y at walk
  induction walk with
  | refl u =>
    intro i a hi
    rw [hi] at ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ht)
    cases b <;> simp [score]
  | @cons u v w k e _ ih =>
    intro i a hi
    subst u
    rcases v with _|⟨l,c⟩
    · contradiction
    have lb := ih ht l c rfl
    have bound := edge i l j a c b e
    omega

theorem cost (hm : 2 ≤ m) (i j : Fin m) (a b : Bool) :
    score i a j b ≤ (dist (dir m) (some (i,a)) (some (j,b)) : ℤ) :=
  potential j b (connected hm i j a b).shortest i a rfl


def contribution (i j : Fin m) : ℤ :=
  if i.val < j.val then 4 * j.val else 0

private theorem layers (hm : 2 ≤ m) (i j : Fin m) :
    contribution i j + contribution j i ≤
    ∑ a : Bool, ∑ b : Bool, (dist (dir m) (some (i,a)) (some (j,b)) : ℤ) := by
  simp only [Fintype.sum_bool]
  have bb := cost hm i j true true
  have ba := cost hm i j true false
  have ab := cost hm i j false true
  have aa := cost hm i j false false
  simp only [contribution,score] at *
  split_ifs at * <;> omega

private theorem rows (m : ℕ) :
    (∑ j : Fin m, ∑ i : Fin m, contribution i j) = ∑ j ∈ range m, 4*(j:ℤ)^2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => 4*(j:ℤ)^2) m]
  apply sum_congr rfl
  intro j _
  unfold contribution
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j.val then (4:ℤ)*j.val else 0) m]
  rw [← sum_filter]
  have f : {i ∈ range m | i < j.val} = range j.val := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [f,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem cube (m : ℕ) :
    6 * (∑ j ∈ range m, 4*(j:ℤ)^2) =
    (2*(m:ℤ))^3 - 3*(2*(m:ℤ))^2 + 4*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

private theorem onBase (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ a : Bool, ∑ b : Bool,
      (dist (dir m) (some (i,a)) (some (j,b)) : ℤ)) ≤ W (dir m) := by
  unfold W
  rw [Fintype.sum_option]
  apply le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => by positivity))
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  exact le_add_of_nonneg_left (by positivity)

end Zig

open Zig in
theorem lower (m : ℕ) (hm : 2 ≤ m) :
    ∃ D, Orientation (cone m) D ∧
      (2*(m:ℤ))^3 - 3*(2*(m:ℤ))^2 ≤ 3*W D := by
  refine ⟨dir m,good m,?_⟩
  have h : (∑ i : Fin m, ∑ j : Fin m, (contribution i j + contribution j i)) ≤ W (dir m) :=
    le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => layers hm i j) (onBase m)
  simp only [sum_add_distrib] at h
  have r : (∑ i : Fin m, ∑ j : Fin m, contribution i j) = ∑ j ∈ range m, 4*(j:ℤ)^2 := by
    rw [sum_comm,rows]
  rw [r,rows] at h
  have e := cube m
  omega

end Wiener
