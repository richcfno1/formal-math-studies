import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Quadrant
noncomputable section
open Finset
abbrev Word := List ℕ
variable {u v w : Word} {n i j : ℕ}

def Avoid (w : Word) : Prop :=
  ∀ a x b, w = a ++ x::b → ∀ y ∈ a, ∀ z ∈ b, y < z → x ≤ z

def Valid (n : ℕ) (w : Word) : Prop :=
  w.Perm (List.range n) ∧ Avoid w

def lift (j : ℕ) (u : Word) : Word := u.map (· + j)

def join (n j : ℕ) (u v : Word) : Word := lift j u ++ n :: v

theorem info : Valid n u ↔ u.length = n ∧ u.Nodup ∧ (∀ x ∈ u, x<n) ∧ Avoid u := by
  constructor
  · rintro ⟨p,a⟩
    exact ⟨by simpa using p.length_eq, p.nodup_iff.mpr List.nodup_range,
      fun _ h => List.mem_range.mp (p.mem_iff.mp h),a⟩
  rintro ⟨l,d,h,a⟩
  have s : u.toFinset = range n := eq_of_subset_of_card_le
    (fun _ e => mem_range.mpr (h _ (List.mem_toFinset.mp e)))
    (by rw [card_range,List.toFinset_card_of_nodup d,l])
  exact ⟨(List.perm_ext_iff_of_nodup d List.nodup_range).mpr
    (fun i => by rw [← List.mem_toFinset,s,mem_range,List.mem_range]),a⟩

theorem cut {a b : Word} {x : ℕ} (h : u ++ n::v = a ++ x::b) :
    (∃ t : Word, u = a ++ x::t ∧ b = t ++ n::v) ∨
    (a=u ∧ x=n ∧ b=v) ∨
    (∃ t : Word, a = u ++ n::t ∧ v = t ++ x::b) := by
  rcases List.append_eq_append_iff.mp h with ⟨t,rfl,e⟩|⟨t,rfl,e⟩
  · cases t with
    | nil =>
      simp at e
      exact .inr (.inl ⟨by simp,e.1.symm,e.2.symm⟩)
    | cons z t =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact .inr (.inr ⟨t,by rw [e.1],e.2⟩)
  cases t with
  | nil =>
    simp at e
    exact .inr (.inl ⟨by simp,e.1,e.2⟩)
  | cons z t =>
    simp only [List.cons_append,List.cons.injEq] at e
    exact .inl ⟨t,by rw [e.1],e.2⟩

theorem avoid_blocks (h : Avoid (u ++ n::v)) : Avoid u ∧ Avoid v := by
  constructor
  · rintro a x b rfl y hy z hz
    exact h a x (b ++ n::v) (by simp) y hy z (by simp [hz])
  rintro a x b rfl y hy z hz
  exact h (u ++ n::a) x b (by simp) y (by simp [hy]) z hz

theorem avoid_join (l : Avoid u) (r : Avoid v) (b : ∀ x ∈ v, x<n) (c : ∀ x ∈ u, x<n)
    (f : ∀ y ∈ u, ∀ z ∈ v, z<y) : Avoid (u ++ n::v) := by
  intro a x t h y hy z hz yz
  rcases cut h with ⟨s,eu,et⟩|⟨rfl,rfl,rfl⟩|⟨s,ea,ev⟩
  · rw [et] at hz
    rcases List.mem_append.mp hz with h'|h'
    · exact l a x s eu y hy z h' yz
    rcases List.mem_cons.mp h' with rfl|e
    · exact le_of_lt (c x (by simp [eu]))
    have q := f y (by simp [eu,hy]) z e
    omega
  · exact False.elim (by have := f y hy z hz; omega)
  rw [ea] at hy
  have q : z ∈ v := by simp [ev,hz]
  rcases List.mem_append.mp hy with h'|h'
  · have := f y h' z q
    omega
  rcases List.mem_cons.mp h' with rfl|e
  · have := b z q
    omega
  exact r s x t ev y e z hz yz

end
end Quadrant
