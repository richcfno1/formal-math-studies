import Moves

namespace PassThreshold
noncomputable section
open scoped Classical

variable {m n a b t : ℕ} {X Y : List ℕ} {p q : Bool}

def row (L R : List ℕ) (a : ℕ) := L ++ a :: R

variable {L R : List ℕ}

theorem row_len : (row L R a).length = (L ++ R).length + 1 := by
  simp [row, Nat.add_assoc]

theorem row_sum : (row L R a).sum = a + (L ++ R).sum := by
  simp only [row, List.sum_append, List.sum_cons]; omega

theorem row_nim : nim (row L R a) = a ^^^ nim (L ++ R) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change x ^^^ nim (row L R a) = a ^^^ (x ^^^ nim (L ++ R))
    rw [ih, ← Nat.xor_assoc, Nat.xor_comm x a, Nat.xor_assoc]

theorem row_cut (L R : List ℕ) (lt : b < a) : Cut (row L R a) (row L R b) := by
  induction L with
  | nil => exact .head R lt
  | cons x _ ih => exact .tail x ih

theorem Cut.rows (c : Cut X Y) :
    ∃ L R a b, b < a ∧ X = row L R a ∧ Y = row L R b := by
  induction c with
  | head R lt => exact ⟨[], R, _, _, lt, rfl, rfl⟩
  | tail x _ ih =>
    obtain ⟨L, R, a, b, lt, rfl, rfl⟩ := ih
    exact ⟨x :: L, R, a, b, lt, rfl, rfl⟩

theorem Cut.from_row (c : Cut (row L R a) Y) :
    (∃ b, b < a ∧ Y = row L R b) ∨
    (∃ T, T.sum < (L ++ R).sum ∧ nim Y = a ^^^ nim T) := by
  induction L generalizing Y with
  | nil =>
    change Cut (a :: R) Y at c
    cases c with
    | head _ lt => exact .inl ⟨_, lt, rfl⟩
    | tail _ h => exact .inr ⟨_, h.sum_lt, rfl⟩
  | cons x L ih =>
    change Cut (x :: row L R a) Y at c
    cases c with
    | @head _ _ b lt =>
      exact .inr ⟨b :: (L ++ R), by simp only [List.cons_append,List.sum_cons]; omega,
        row_nim (L := b :: L) (R := R)⟩
    | tail _ h =>
      rcases ih h with ⟨b,lt,e⟩ | ⟨T,lt,u⟩
      · exact .inl ⟨b,lt,by rw [e];rfl⟩
      · refine .inr ⟨x :: T, by simp only [List.cons_append,List.sum_cons]; omega, ?_⟩
        rw [nim, u, nim, ← Nat.xor_assoc, Nat.xor_comm x a, Nat.xor_assoc]

end
end PassThreshold
