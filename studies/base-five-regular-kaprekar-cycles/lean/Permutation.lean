import Regions
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Kaprekar
open Finset


variable {α : Type} {a b c x y z : α}

theorem perm2 (h : [a,b].Perm [x,y]) : a=x ∧ b=y ∨ a=y ∧ b=x := by
  have q := h.mem_iff.mp (show a ∈ [a,b] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using h.cons_inv⟩
  have e := h.trans (List.Perm.swap a x [])
  exact Or.inr ⟨rfl,by simpa using e.cons_inv⟩

theorem perm3 : [a,b,c].Perm [x,y,z] ↔
    (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨
    (a=y ∧ b=x ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨
    (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x) := by
  constructor
  · intro h
    have q := h.mem_iff.mp (show a ∈ [a,b,c] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl|rfl
    · have := perm2 h.cons_inv
      rcases this with t|t
      · exact Or.inl ⟨rfl,t⟩
      exact Or.inr (Or.inl ⟨rfl,t⟩)
    · have := perm2 (h.trans (List.Perm.swap a x [z])).cons_inv
      right; right
      rcases this with t|t
      · exact Or.inl ⟨rfl,t⟩
      exact Or.inr (Or.inl ⟨rfl,t⟩)
    have := perm2 (h.trans (List.perm_cons_append_cons (l₁:=[x,y]) (l₂:=[]) a
      (List.Perm.refl _)).symm).cons_inv
    right; right; right; right
    rcases this with t|t
    · exact Or.inl ⟨rfl,t⟩
    exact Or.inr ⟨rfl,t⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact .refl _
  · exact .cons _ (.swap _ _ _)
  · exact .swap _ _ _
  · exact (List.Perm.cons a (List.Perm.swap c b [])).trans (.swap _ _ _)
  · exact List.perm_cons_append_cons (l₁:=[b,c]) (l₂:=[]) a (.refl _)
  exact (List.perm_cons_append_cons (l₁:=[b,c]) (l₂:=[]) a (.refl _)).trans (.swap _ _ _)

variable {r : ℕ}

def parts (u : Triple) : List ℕ := [u.a,u.a+u.b,u.c]

def residues (r : ℕ) (u : Triple) : List (ZMod r) := (parts u).map Nat.cast

def scale (d : ZMod r) (L : List (ZMod r)) := L.map (d * ·)

def Same (L M : List (ZMod r)) : Prop :=
  L.Perm M ∨ L.Perm (M.map (-·))

variable {L M N : List (ZMod r)}

theorem Same.refl (L : List (ZMod r)) : Same L L := Or.inl (.refl _)

theorem Same.symm (h : Same L M) : Same M L := by
  rcases h with e|e
  · exact Or.inl e.symm
  exact Or.inr (by simpa [Function.comp_def] using e.symm.map (-·))

theorem Same.trans (h : Same L M) (g : Same M N) : Same L N := by
  rcases h with e|e <;> rcases g with f|f
  · exact Or.inl (e.trans f)
  · exact Or.inr (e.trans f)
  · exact Or.inr (e.trans (f.map (-·)))
  exact Or.inl (by simpa [Function.comp_def] using e.trans (f.map (-·)))

theorem Same.scale (d : ZMod r) (h : Same L M) : Same (Kaprekar.scale d L) (Kaprekar.scale d M) := by
  rcases h with e|e
  · exact Or.inl (e.map _)
  exact Or.inr (by simpa [Kaprekar.scale,Function.comp_def] using e.map (d * ·))

theorem scale_mul (d e : ZMod r) (L : List (ZMod r)) :
    scale d (scale e L) = scale (d*e) L := by simp [scale,Function.comp_def,mul_assoc]

theorem scale_one (L : List (ZMod r)) : scale 1 L = L := by simp [scale]

theorem scale_sign {d : ZMod r} (e : d=1 ∨ d= -1) (L : List (ZMod r)) :
    Same (scale d L) L := by
  rcases e with rfl|rfl
  · rw [scale_one]; exact Same.refl _
  exact Or.inr (by simp [scale])

end Kaprekar
