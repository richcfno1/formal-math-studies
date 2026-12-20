import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Profile
open Polynomial Finset


abbrev Parts := List (ℕ × Bool)
abbrev Poly := Polynomial ℤ

def top : Parts → ℕ
  | [] => 0
  | (i,_)::_ => i

/-- Decreasing part sizes, once or twice each. The final jump to 0 is included. -/
def Valid : Parts → Prop
  | [] => True
  | (i,_)::l => top l< i ∧ i≤top l+2 ∧ Valid l

def mass : Parts → ℕ
  | [] => 0
  | (i,b)::l => (if b then 2*i else i)+mass l

def allowed (n : ℕ) (L : Finset Parts) := L.filter (fun l => n+1≤top l+2)

def attachSize (n : ℕ) (L : Finset Parts) :=
  (L.image (List.cons (n,false))) ∪ L.image (List.cons (n,true))

def parts : ℕ → Finset Parts
  | 0 => {[]}
  | n+1 => parts n ∪ attachSize (n+1) (allowed n (parts n))

def series (L : Finset Parts) : Poly := ∑ l ∈ L, X^(mass l)
def P (n : ℕ) := series (parts n)
def H (n : ℕ) : Poly := 1+X^n+X^(2*n)

theorem mem_parts {l : Parts} {n : ℕ} : l∈parts n ↔ Valid l ∧ top l≤n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [parts,Valid,top]
    | cons p l =>
      obtain ⟨i,b⟩ := p
      simp [parts,Valid,top]
      omega
  | succ n ih =>
    cases l with
    | nil => rw [parts];simp [attachSize,ih,Valid,top]
    | cons p l =>
      obtain ⟨i,b⟩ := p
      cases b <;> by_cases h : Valid l <;> rw [parts] <;>
        simp [attachSize,allowed,ih,Valid,top,h] <;> omega

theorem parts_mono {n m : ℕ} (h : n≤m) : parts n⊆parts m := by
  intro l hl
  exact mem_parts.mpr ⟨(mem_parts.mp hl).1,(mem_parts.mp hl).2.trans h⟩

theorem split_parts (n : ℕ) : Disjoint (parts n) (attachSize (n+1) (allowed n (parts n))) := by
  rw [Finset.disjoint_left]
  intro l hl
  have hh := (mem_parts.mp hl).2
  simp only [attachSize,Finset.mem_union,Finset.mem_image]
  rintro (⟨l,_,rfl⟩|⟨l,_,rfl⟩) <;> simp [top] at hh

theorem attach_eval (n : ℕ) (L : Finset Parts) :
    series (attachSize n L)=(H n-1)*series L := by
  have hd : Disjoint (L.image (List.cons (n,false))) (L.image (List.cons (n,true))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨l,_,rfl⟩ ⟨l',_,he⟩
    simp at he
  have hi (b : Bool) : Set.InjOn (List.cons (n,b)) (L : Set Parts) := by
    intro a _ c _ he
    simpa using he
  unfold series attachSize
  rw [Finset.sum_union hd,Finset.sum_image (hi false),Finset.sum_image (hi true)]
  simp [mass,pow_add,← Finset.mul_sum,H]
  ring

theorem update (n : ℕ) : P (n+1)=P n+(H (n+1)-1)*series (allowed n (parts n)) := by
  rw [P,parts,← attach_eval]
  exact Finset.sum_union (split_parts n)

theorem step (n : ℕ) :
    P (n+3)=P (n+2)+(H (n+3)-1)*(P (n+2)-P n) := by
  rw [update]
  have he : allowed (n+2) (parts (n+2))=parts (n+2) \ parts n := by
    ext l
    simp only [allowed,Finset.mem_filter,Finset.mem_sdiff,mem_parts]
    by_cases h : Valid l <;> simp [h]
  rw [he,P,P,series,series,series]
  rw [← eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (f:=fun l => (X:Poly)^mass l)
    (parts_mono (show n≤n+2 by omega)))]

theorem first (n : ℕ) (hn : n≤1) : P (n+1)=H (n+1)*P n := by
  rw [update]
  have he : allowed n (parts n)=parts n := by
    ext l
    simp only [allowed,Finset.mem_filter]
    exact ⟨And.left,fun h => ⟨h,by omega⟩⟩
  rw [he,P]
  ring

theorem start : P 0=1 := by simp [P,parts,series,mass]
theorem one : P 1=H 1 := by rw [first 0 (by decide),start,mul_one]
theorem two : P 2=H 2*H 1 := by rw [first 1 (by decide),one]

end Profile
