import Criterion

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

/-- Hub o, short arms o-p-q and long arms o-a-b-s with leaves u,v at s. -/
inductive Node (t r : ℕ)
  | o
  | p (i : Fin t)
  | q (i : Fin t)
  | a (j : Fin r)
  | b (j : Fin r)
  | s (j : Fin r)
  | u (j : Fin r)
  | v (j : Fin r)
  deriving Fintype

open Node
variable {t r : ℕ}

def up : Node t r → Node t r
  | o => o
  | p _ => o
  | q i => p i
  | a _ => o
  | b i => a i
  | s i => b i
  | u i => s i
  | v i => s i

def child (x y : Node t r) : Prop := x ≠ o ∧ up x = y

def family (t r : ℕ) : SimpleGraph (Node t r) where
  Adj x y := child x y ∨ child y x
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨by intro x; cases x <;> simp [child,up]⟩

def red : Node t r → Prop
  | p _ | a _ | s _ => True
  | _ => False

def marks (t r : ℕ) : Finset (Node t r) := {x | red x}

def retained : Node t r → Prop
  | s _ => False
  | _ => True

def forest (t r : ℕ) : SimpleGraph (Node t r) where
  Adj x y := child x y ∧ retained x ∨ child y x ∧ retained y
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨by intro x; cases x <;> simp [child,up]⟩

@[simp] theorem marked (x : Node t r) : x ∈ marks t r ↔ red x := by
  simp [marks]

abbrev Codes (t r : ℕ) :=
  Option (Fin t ⊕ Fin t ⊕ Fin r ⊕ Fin r ⊕ Fin r ⊕ Fin r ⊕ Fin r)

def enumerate (t r : ℕ) : Codes t r ≃ Node t r where
  toFun z := z.elim o (Sum.elim p (Sum.elim q
    (Sum.elim a (Sum.elim b (Sum.elim s (Sum.elim u v))))))
  invFun
    | o => none
    | p i => some (.inl i)
    | q i => some (.inr (.inl i))
    | a i => some (.inr (.inr (.inl i)))
    | b i => some (.inr (.inr (.inr (.inl i))))
    | s i => some (.inr (.inr (.inr (.inr (.inl i)))))
    | u i => some (.inr (.inr (.inr (.inr (.inr (.inl i))))))
    | v i => some (.inr (.inr (.inr (.inr (.inr (.inr i))))))
  left_inv := by
    intro z
    cases z with
    | none => rfl
    | some z =>
      rcases z with _|_|_|_|_|_|_ <;> rfl
  right_inv := by intro z; cases z <;> rfl

theorem order (t r : ℕ) : Fintype.card (Node t r) = 1 + 2*t + 5*r := by
  rw [← Fintype.card_congr (enumerate t r)]
  simp [Codes]
  omega

theorem sum_node (f : Node t r → ℕ) :
    (∑ x, f x) = f o + ∑ i, (f (p i) + f (q i)) +
    ∑ j, (f (a j) + f (b j) + f (s j) + f (u j) + f (v j)) := by
  rw [← Equiv.sum_comp (enumerate t r) f]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, sum_add_distrib]
  simp [enumerate,add_assoc]

def bit (D : Finset V) (x : V) : ℕ := if x ∈ D then 1 else 0

theorem size_split (D : Finset (Node t r)) :
    #D = bit D o + (∑ i, (bit D (p i) + bit D (q i))) +
    ∑ j, (bit D (a j) + bit D (b j) + bit D (s j) + bit D (u j) + bit D (v j)) := by
  rw [← sum_node]
  simp [bit]

end Certified
