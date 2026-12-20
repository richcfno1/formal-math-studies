import Exceptions

/-! Beyond layer seven, removing the largest layer leaves the reduced bin last
in every exceptional descent. The first three capacities are therefore fixed. -/
namespace Galaxy

def Small (a b c : ℕ) :=
  (a = 1 ∧ b = 1 ∧ c = 1) ∨
  (a = 1 ∧ b = 2 ∧ c = 2) ∨
  (a = 2 ∧ b = 2 ∧ c = 2) ∨
  (a = 2 ∧ b = 3 ∧ c = 3) ∨
  (a = 3 ∧ b = 3 ∧ c = 3) ∨
  (a = 4 ∧ b = 4 ∧ c = 4)

theorem Small.low {a b c : ℕ} (q : Small a b c) : a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 := by
  unfold Small at q
  omega

theorem stable {k : ℕ} (m : 7 ≤ k) : Front k (fun a b c _ => Small a b c) := by
  induction k, m using Nat.le_induction with
  | base =>
    intro a b c d s t u e h
    have w := front7 s t u e h
    unfold Bad7 at w
    rcases w with w|w|w|w|w|w <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := w <;> unfold Small <;> decide
  | succ k m ih =>
    intro a b c d s t u e h
    have w := descent ih s t u e h
    have l : 4*k < tri (k+1)+1 := by
      have := tri_formula (k+1)
      nlinarith
    have r : 2*k+18 < tri (k+1)+1 := by
      have := tri_formula (k+1)
      nlinarith
    rcases w with p|⟨p,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
    · omega
    · have := f.low; omega
    · have := f.low; omega
    · have := f.low; omega
    · exact f

end Galaxy
