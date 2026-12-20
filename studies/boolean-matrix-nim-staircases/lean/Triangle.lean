import Structure

namespace MatrixNim
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {s t : Finset V} {E : V → V → Prop} {p : V → V} {x y : V}

abbrev Line := Bool × ℕ

def rect (m n : ℕ) : Finset Line :=
  ({false} ×ˢ range m) ∪ ({true} ×ˢ range n)

def cell (M : ℕ → ℕ → Prop) (x y : Line) : Prop :=
  (x.1 = false ∧ y.1 = true ∧ M x.2 y.2) ∨
  (y.1 = false ∧ x.1 = true ∧ M y.2 x.2)

def matrix (m n : ℕ) (M : ℕ → ℕ → Prop) := gr (cell M) (rect m n)

theorem cell_board (M : ℕ → ℕ → Prop) : Board (cell M) Prod.fst := by
  constructor
  · intro x y h; exact Or.symm h
  · intro x y h; unfold cell at h; grind

def upper (i j : ℕ) : Prop := i ≤ j

theorem in_square {n : ℕ} {x : Line} : x ∈ rect n n ↔ x.2 < n := by
  rcases x with ⟨b,i⟩
  cases b <;> simp [rect]

theorem nested_upper (n : ℕ) : Nested (cell upper) Prod.fst (rect n n) := by
  rintro ⟨b,i⟩ _ ⟨c,j⟩ _ eq
  change b = c at eq
  subst c
  cases b
  · rcases Nat.le_total i j with le | le
    · right; intro z _ e; simp [cell,upper] at *; exact ⟨e.1,Nat.le_trans le e.2⟩
    · left; intro z _ e; simp [cell,upper] at *; exact ⟨e.1,Nat.le_trans le e.2⟩
  · rcases Nat.le_total i j with le | le
    · left; intro z _ e; simp [cell,upper] at *; exact ⟨e.1,Nat.le_trans e.2 le⟩
    · right; intro z _ e; simp [cell,upper] at *; exact ⟨e.1,Nat.le_trans e.2 le⟩

def partner (i : ℕ) := if i % 2 = 0 then i + 1 else i - 1

def adjacent (x : Line) : Line := (x.1, partner x.2)

theorem partner_inv (i : ℕ) : partner (partner i) = i := by
  unfold partner
  split <;> split <;> omega

theorem adjacent_match (n : ℕ) (ev : n % 2 = 0) : Match Prod.fst (rect n n) adjacent := by
  constructor
  · intro x h
    rw [in_square] at h ⊢
    simp only [adjacent,partner]
    split <;> omega
  · intro x _; simp [adjacent,partner_inv]
  · intro x _ e
    have ne : partner x.2 = x.2 := congrArg Prod.snd e
    unfold partner at ne
    split at ne <;> omega
  · intro x _; rfl

theorem adjacent_block (n : ℕ) : Block (cell upper) (rect n n) adjacent := by
  rintro ⟨b,i⟩ _ ⟨c,j⟩ _ e
  cases b <;> cases c <;> simp [cell,upper,adjacent] at e ⊢
  all_goals unfold partner; split <;> split <;> omega

/-- Curran, Locke and Low. INTEGERS 23 (2023), #G4, Conjecture 1. -/
theorem conjecture_one (n : ℕ) (_hn : 2 ≤ n) (ev : n % 2 = 0) :
    matrix n n (fun i j => i ≤ j) = 0 :=
  block_zero (cell_board upper) (adjacent_match n ev) (adjacent_block n)

end
end MatrixNim
