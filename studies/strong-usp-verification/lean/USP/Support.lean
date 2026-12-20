import USP.Puzzle
import USP.Columns

namespace SUSP
open Family Mark

variable {I : Type} [DecidableEq I] (s : Equiv.Perm I) (E : Edges I)
  [∀ i j k, Decidable (E i j k)]

theorem diag (a : Row I) : survives (color s E) a a a := by
  intro v
  cases color s E a v <;> simp [good]

theorem dcase (lin : Linear E) (i j k : I) (h : E i j k) :
    survives (color s E) (X,i) (Y,j) (Z,k) := by
  intro v
  cases v with
  | unif p => cases p <;> simp [color, Perm.run, good]
  | sp x y => simp [color, shift, good]; grind
  | sq x y => simp [color, shift, good]; grind
  | one v => rcases v with ⟨f,l⟩; cases f <;> simp [color, good, fillD]
  | pair a b =>
    simp [color, good, fillD, pick]
    have yz : E a j k → i = a := lin.yz h
    have xz : E i b k → j = b := lin.xz h
    grind

theorem pcase (hs : ∀ i, s i ≠ i) (i : I) :
    survives (color s E) (Y,i) (Z,i) (X,i) := by
  intro v
  cases v with
  | unif p => cases p <;> simp [color, Perm.run, good]
  | sp x y => simp [color, shift, good]; grind
  | sq x y => have := hs x; simp [color, shift, good]; grind
  | one v => simp [color, good, fill]; grind
  | pair a b => simp [color, good, fill]; grind

theorem qcase (hs : ∀ i, s i ≠ i) (i : I) :
    survives (color s E) (Z,i) (X,i) (Y,s i) := by
  intro v
  cases v with
  | unif p => cases p <;> simp [color, Perm.run, good]
  | sp x y => have := hs i; simp [color, shift, good]; grind
  | sq x y => simp [color, shift, good]; grind
  | one v => simp [color, good, fill]; grind
  | pair a b => simp [color, good, fill]; grind

theorem shape (x y z : Family) :
    (∀ p : Perm, good (p.run x = X) (p.run y = Y) (p.run z = Z)) →
    (x = X ∧ y = X ∧ z = X) ∨ (x = Y ∧ y = Y ∧ z = Y) ∨ (x = Z ∧ y = Z ∧ z = Z) ∨
    (x = X ∧ y = Y ∧ z = Z) ∨ (x = Y ∧ y = Z ∧ z = X) ∨ (x = Z ∧ y = X ∧ z = Y) ∨
    (x = X ∧ y = Z ∧ z = Y) ∨ (x = Y ∧ y = X ∧ z = Z) ∨ (x = Z ∧ y = Y ∧ z = X) := by
  intro h
  have a := h .xyz
  have b := h .yzx
  have c := h .zxy
  have d := h .xzy
  have e := h .zyx
  have f := h .yxz
  cases x <;> cases y <;> cases z <;> simp_all [good, Perm.run]

theorem only_target (a b c : Row I) (h : survives (color s E) a b c) :
    target s E a b c := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  rcases c with ⟨z,k⟩
  have ht := shape x y z fun p => h (.unif p)
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h₁ := h (.sp j true)
    have h₂ := h (.one (X,i))
    simp [good, color, shift, fill] at h₁ h₂
    left
    grind
  · have h₁ := h (.sp k true)
    have h₂ := h (.one (Y,j))
    simp [good, color, shift, fill] at h₁ h₂
    left
    grind
  · have h₁ := h (.sp i false)
    have h₂ := h (.one (Z,k))
    simp [good, color, shift, fill] at h₁ h₂
    left
    grind
  · have he := h (.pair i j)
    simp [good, color, fillD, pick] at he
    exact .inr (.inl ⟨i,j,k,rfl,rfl,rfl,he⟩)
  · have h₁ := h (.sp i true)
    have h₂ := h (.sp i false)
    simp [good, color, shift] at h₁ h₂
    right; right; left
    exact ⟨i,rfl,by grind,by grind⟩
  · have h₁ := h (.sq (s.symm k) true)
    have h₂ := h (.sq (s.symm k) false)
    simp [good, color, shift] at h₁ h₂
    right; right; right
    exact ⟨s.symm k,by grind,by grind,by simp⟩
  · have h₁ := h (.sp k true)
    simp [good, color, shift] at h₁
    grind
  · have h₁ := h (.sq (s.symm i) false)
    simp [good, color, shift] at h₁
    grind
  · have h₁ := h (.sp i false)
    simp [good, color, shift] at h₁
    grind

theorem support (hs : ∀ i, s i ≠ i) (lin : Linear E) (a b c : Row I) :
    survives (color s E) a b c ↔ target s E a b c := by
  refine ⟨only_target s E a b c, ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨i,j,k,rfl,rfl,rfl,h⟩ | ⟨i,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩)
  · exact diag s E _
  · exact dcase s E lin i j k h
  · exact pcase s E hs i
  · exact qcase s E hs i

end SUSP
