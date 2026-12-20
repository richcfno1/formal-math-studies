import USP.Basic

namespace SUSP
open Family

inductive Mark where | D | P | Q deriving DecidableEq, Repr
open Mark

inductive Perm where | xyz | yzx | zxy | xzy | zyx | yxz deriving DecidableEq, Fintype
def Perm.run : Perm → Family → Family
  | .xyz, i => i
  | .yzx, X => Y
  | .yzx, Y => Z
  | .yzx, Z => X
  | .zxy, X => Z
  | .zxy, Y => X
  | .zxy, Z => Y
  | .xzy, X => X
  | .xzy, Y => Z
  | .xzy, Z => Y
  | .zyx, X => Z
  | .zyx, Y => Y
  | .zyx, Z => X
  | .yxz, X => Y
  | .yxz, Y => X
  | .yxz, Z => Z

def slot : Family → Mark → Family
  | f,D => f
  | X,P => Z
  | Y,P => X
  | Z,P => Y
  | X,Q => Y
  | Y,Q => Z
  | Z,Q => X

@[simp] theorem xx (m) : slot X m = X ↔ m = D := by cases m <;> decide
@[simp] theorem xy (m) : slot X m = Y ↔ m = Q := by cases m <;> decide
@[simp] theorem xz (m) : slot X m = Z ↔ m = P := by cases m <;> decide
@[simp] theorem yx (m) : slot Y m = X ↔ m = P := by cases m <;> decide
@[simp] theorem yy (m) : slot Y m = Y ↔ m = D := by cases m <;> decide
@[simp] theorem yz (m) : slot Y m = Z ↔ m = Q := by cases m <;> decide
@[simp] theorem zx (m) : slot Z m = X ↔ m = Q := by cases m <;> decide
@[simp] theorem zy (m) : slot Z m = Y ↔ m = P := by cases m <;> decide
@[simp] theorem zz (m) : slot Z m = Z ↔ m = D := by cases m <;> decide

inductive Column (I : Type) where
  | unif (p : Perm)
  | sp (i : I) (b : Bool)
  | sq (i : I) (b : Bool)
  | one (r : Row I)
  | pair (i j : I)
deriving DecidableEq, Fintype

variable {I : Type} [DecidableEq I]
def shift (a b : Mark) (i j : I) (d : Bool) : Row I → Mark
  | (X,k) => if k = i ∧ d = true then b else a
  | (Y,k) => if k = j then b else a
  | (Z,k) => if k = i ∧ d = false then b else a

def fill (U : Row I → Bool) : Row I → Mark
  | (X,i) => if U (X,i) then D else if U (Z,i) then Q else P
  | (Y,i) => if U (Y,i) then D else P
  | (Z,i) => if U (Z,i) then D else if U (X,i) || U (Y,i) then Q else P

omit [DecidableEq I] in
theorem fillD (U : Row I → Bool) (r : Row I) : fill U r = D ↔ U r = true := by
  rcases r with ⟨f,i⟩
  cases f <;> simp [fill] <;> grind

variable (s : Equiv.Perm I) (E : Edges I) [∀ i j k, Decidable (E i j k)]
def pick (i j : I) : Row I → Bool
  | (X,k) => decide (k=i)
  | (Y,k) => decide (k=j)
  | (Z,k) => decide (E i j k)

def color (r : Row I) : Column I → Family
  | .unif p => p.run r.1
  | .sp i d => slot r.1 (shift P Q i i d r)
  | .sq i d => slot r.1 (shift Q P i (s i) d r)
  | .one v => slot r.1 (fill (fun z => decide (z=v)) r)
  | .pair i j => slot r.1 (fill (pick E i j) r)

theorem color_injective : Function.Injective (color s E) := by
  rintro ⟨f,i⟩ ⟨g,j⟩ h
  have hg := congrFun h (.unif .xyz)
  simp [color, Perm.run] at hg
  subst g
  have he := congrFun h (.one (f,i))
  have hm : color s E (f,i) (.one (f,i)) = f := by cases f <;> simp [color,fillD]
  rw [hm] at he
  have hh : color s E (f,j) (.one (f,i)) = f := he.symm
  cases f <;> simp [color,fillD] at hh <;> simp [hh]

def columnEquiv (A : Type) : Column A ≃
    (Perm ⊕ (A × Bool) ⊕ (A × Bool) ⊕ (Family × A) ⊕ (A × A)) where
  toFun
    | .unif p => .inl p
    | .sp i b => .inr (.inl (i,b))
    | .sq i b => .inr (.inr (.inl (i,b)))
    | .one r => .inr (.inr (.inr (.inl r)))
    | .pair i j => .inr (.inr (.inr (.inr (i,j))))
  invFun
    | .inl p => .unif p
    | .inr (.inl (i,b)) => .sp i b
    | .inr (.inr (.inl (i,b))) => .sq i b
    | .inr (.inr (.inr (.inl r))) => .one r
    | .inr (.inr (.inr (.inr (i,j)))) => .pair i j
  left_inv := by intro c; cases c <;> rfl
  right_inv := by rintro (a|b|c|d|e) <;> rfl

theorem family_card : Fintype.card Family = 3 := by decide

theorem column_card (I : Type) [Fintype I] :
    Fintype.card (Column I) = Fintype.card I ^ 2 + 7 * Fintype.card I + 6 := by
  have hp : Fintype.card Perm = 6 := by decide
  rw [Fintype.card_congr (columnEquiv I)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hp, family_card, pow_two]
  omega

end SUSP
