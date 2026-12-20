import Std

namespace PassThreshold
notation "ℕ" => Nat
noncomputable section
open scoped Classical

variable {m n a b t : ℕ} {X Y : List ℕ} {p q : Bool}

theorem xor_cancel (a b : ℕ) : a ^^^ b ^^^ b = a := by simp [Nat.xor_assoc]

theorem xor_eq (a b t : ℕ) : a ^^^ b = t ↔ a = t ^^^ b := by
  constructor
  · intro h
    rw [← h, xor_cancel]
  · intro h
    rw [h, xor_cancel]

theorem parity (a b : ℕ) : (a ^^^ b) % 2 = (a + b) % 2 := by
  have := Nat.xor_mod_two_eq_one (a := a) (b := b)
  omega

theorem toggle (a : ℕ) :
    (a ^^^ 1) = if a % 2 = 0 then a + 1 else a - 1 := by
  have h : (a ^^^ 1) / 2 = a / 2 := by rw [Nat.xor_div_two]; simp
  have := parity a 1
  split <;> omega

theorem xor_le (a b : ℕ) : a ^^^ b ≤ a + b := by
  by_cases h : a + b = 0
  · obtain rfl : a = 0 := by omega
    simp
  have d := xor_le (a / 2) (b / 2)
  rw [← Nat.xor_div_two] at d
  have := parity a b
  omega
termination_by a + b
decreasing_by omega

theorem split_lt (t a b : ℕ) (h : t < a ^^^ b) :
    t ^^^ b < a ∨ t ^^^ a < b := by
  by_cases d : t / 2 < (a ^^^ b) / 2
  · rw [Nat.xor_div_two] at d
    have e := split_lt (t / 2) (a / 2) (b / 2) d
    rw [← Nat.xor_div_two, ← Nat.xor_div_two] at e
    omega
  have e : t / 2 = (a ^^^ b) / 2 := by omega
  have eb : (t ^^^ b) / 2 = a / 2 := by
    rw [Nat.xor_div_two, e, Nat.xor_div_two, xor_cancel]
  have ea : (t ^^^ a) / 2 = b / 2 := by
    rw [Nat.xor_div_two, e, Nat.xor_comm a b, Nat.xor_div_two, xor_cancel]
  have := parity t a
  have := parity t b
  have := parity a b
  omega
termination_by a + b
decreasing_by
  have := xor_le a b
  omega

def nim : List ℕ → ℕ
  | [] => 0
  | a :: L => a ^^^ nim L

theorem nim_le (X : List ℕ) : nim X ≤ X.sum := by
  induction X with
  | nil => exact Nat.le_refl 0
  | cons a X ih => exact Nat.le_trans (xor_le a _) (Nat.add_le_add_left ih a)

inductive Cut : List ℕ → List ℕ → Prop where
  | head (X : List ℕ) {a b : ℕ} (smaller : b < a) : Cut (a :: X) (b :: X)
  | tail (a : ℕ) {X Y : List ℕ} (rest : Cut X Y) : Cut (a :: X) (a :: Y)

theorem Cut.sum_lt (h : Cut X Y) : Y.sum < X.sum := by
  induction h <;> simp only [List.sum_cons] <;> omega

theorem Cut.len (h : Cut X Y) : Y.length = X.length := by
  induction h <;> simp_all

theorem Cut.nim_ne (h : Cut X Y) : nim Y ≠ nim X := by
  induction h with
  | head Z h =>
    simp only [nim]
    rw [Ne, xor_eq, xor_cancel]
    omega
  | tail a _ ih =>
    simp only [nim]
    rw [Nat.xor_comm a, Nat.xor_comm a, Ne, xor_eq, xor_cancel]
    exact ih

theorem reach (X : List ℕ) (t : ℕ) (h : t < nim X) :
    ∃ Y, Cut X Y ∧ nim Y = t := by
  induction X generalizing t with
  | nil => simp [nim] at h
  | cons a X ih =>
    rcases split_lt t a (nim X) h with lt | lt
    · exact ⟨_, .head _ lt, xor_cancel _ _⟩
    · obtain ⟨Y, c, hy⟩ := ih _ lt
      refine ⟨_, .tail a c, ?_⟩
      rw [nim, hy, Nat.xor_comm a, xor_cancel]

/-- Isolate the changed coordinate, collecting the untouched piles in Z.
The last clause transports every alternative change back to the same coordinate. -/
theorem Cut.isolate (h : Cut X Y) :
    ∃ (a b : ℕ) (Z : List ℕ), b < a ∧ X.length = Z.length + 1 ∧
      X.sum = a + Z.sum ∧ Y.sum = b + Z.sum ∧
      nim X = a ^^^ nim Z ∧ nim Y = b ^^^ nim Z ∧
      ∀ c, c < a → ∃ W, Cut X W ∧ W.sum = c + Z.sum ∧ nim W = c ^^^ nim Z := by
  induction h with
  | head Z lt => exact ⟨_, _, Z, lt, rfl, rfl, rfl, rfl, rfl, fun _ l => ⟨_, .head _ l, rfl, rfl⟩⟩
  | tail x h ih =>
    obtain ⟨a,b,Z,lt,len,s,s',e,e',alt⟩ := ih
    have swap (d : ℕ) : x ^^^ (d ^^^ nim Z) = d ^^^ (x ^^^ nim Z) := by
      rw [← Nat.xor_assoc, Nat.xor_comm x d, Nat.xor_assoc]
    refine ⟨a, b, x :: Z, lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [len]
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons]; omega
    · rw [nim, e, nim, swap]
    · rw [nim, e', nim, swap]
    · intro c l
      obtain ⟨W, v, u, w⟩ := alt c l
      refine ⟨_, .tail x v, ?_, ?_⟩
      · simp only [List.sum_cons]; omega
      · rw [nim, w, nim, swap]

end
end PassThreshold
