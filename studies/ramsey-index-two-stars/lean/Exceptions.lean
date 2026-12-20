import Packing

/-! All exceptions after sorting. The displayed pure certificates are precisely
the nonexceptional outcomes of a descent through k ≤ 7. -/
namespace Galaxy

def Bad1 (_a _b _c _d : ℕ) := False

theorem front1 : Front 1 Bad1 := by
  intro a b c d s t u e h
  rw [show tri 1 + 1 = 2 by decide] at e
  have p : 1 ≤ d := by omega
  exact h (by simpa [Nat.sub_add_cancel p] using
    (Pure.zero (a := a) (b := b) (c := c) (d := d-1)).D)

def Bad2 (a b c d : ℕ) :=
  a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1

theorem front2 : Front 2 Bad2 := by
  intro a b c d s t u e h
  have w := descent front1 s t u e h
  rw [show tri 2 + 1 = 4 by decide] at e
  unfold Bad1 at w
  unfold Bad2
  rcases w with r | ⟨r,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
  · exact ⟨by omega,by omega,by omega,by omega⟩
  · exact False.elim f
  · exact False.elim f
  · exact False.elim f
  · exact False.elim f

def Bad3 (a b c d : ℕ) :=
  a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 4 ∨
  a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 2

theorem front3 : Front 3 Bad3 := by
  intro a b c d s t u e h
  have w := descent front2 s t u e h
  rw [show tri 3 + 1 = 7 by decide] at e
  unfold Bad2 at w
  unfold Bad3
  rcases w with r | ⟨r,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
  · right; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩

def Bad4 (a b c d : ℕ) :=
  a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 8 ∨
  a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 6 ∨
  a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 5 ∨
  a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 3

theorem front4 : Front 4 Bad4 := by
  intro a b c d s t u e h
  have w := descent front3 s t u e h
  rw [show tri 4 + 1 = 11 by decide] at e
  unfold Bad3 at w
  unfold Bad4
  have ex0 : ¬ (a = 1 ∧ b = 1 ∧ c = 4 ∧ d = 5) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 1) (c := 0) (d := 0)).A.D.D.C
  rcases w with r | ⟨r,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
  · right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; left; exact ⟨by omega,by omega,by omega,by omega⟩

def Bad5 (a b c d : ℕ) :=
  a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 13 ∨
  a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 11 ∨
  a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 10 ∨
  a = 2 ∧ b = 2 ∧ c = 6 ∧ d = 6 ∨
  a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 8 ∨
  a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 7 ∨
  a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 4

theorem front5 : Front 5 Bad5 := by
  intro a b c d s t u e h
  have w := descent front4 s t u e h
  rw [show tri 5 + 1 = 16 by decide] at e
  unfold Bad4 at w
  unfold Bad5
  have ex0 : ¬ (a = 1 ∧ b = 2 ∧ c = 6 ∧ d = 7) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).A.B.D.D.C
  have ex1 : ¬ (a = 2 ∧ b = 2 ∧ c = 5 ∧ d = 7) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 1) (c := 0) (d := 0)).B.A.D.D.C
  rcases w with r | ⟨r,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
  · right; right; right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩

def Bad6 (a b c d : ℕ) :=
  a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 19 ∨
  a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 17 ∨
  a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 16 ∨
  a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 14 ∨
  a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 13 ∨
  a = 3 ∧ b = 3 ∧ c = 8 ∧ d = 8 ∨
  a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 10

theorem front6 : Front 6 Bad6 := by
  intro a b c d s t u e h
  have w := descent front5 s t u e h
  rw [show tri 6 + 1 = 22 by decide] at e
  unfold Bad5 at w
  unfold Bad6
  have ex0 : ¬ (a = 2 ∧ b = 2 ∧ c = 6 ∧ d = 12) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 1) (c := 0) (d := 0)).B.A.D.D.D.C
  have ex1 : ¬ (a = 2 ∧ b = 3 ∧ c = 8 ∧ d = 9) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).C.A.B.D.D.C
  have ex2 : ¬ (a = 2 ∧ b = 6 ∧ c = 6 ∧ d = 8) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 0) (d := 1)).C.A.D.D.C.B
  have ex3 : ¬ (a = 3 ∧ b = 3 ∧ c = 7 ∧ d = 9) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).B.B.A.D.D.C
  rcases w with r | ⟨r,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
  · exfalso; omega
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (ex2 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · exact False.elim (ex3 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (ex2 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex3 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex3 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩

def Bad7 (a b c d : ℕ) :=
  a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 26 ∨
  a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 24 ∨
  a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 23 ∨
  a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 21 ∨
  a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 20 ∨
  a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 17

theorem front7 : Front 7 Bad7 := by
  intro a b c d s t u e h
  have w := descent front6 s t u e h
  rw [show tri 7 + 1 = 29 by decide] at e
  unfold Bad6 at w
  unfold Bad7
  have ex0 : ¬ (a = 3 ∧ b = 3 ∧ c = 8 ∧ d = 15) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).B.B.A.D.D.D.C
  have ex1 : ¬ (a = 3 ∧ b = 8 ∧ c = 8 ∧ d = 10) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 0) (d := 1)).B.C.A.D.D.C.B
  have ex2 : ¬ (a = 4 ∧ b = 4 ∧ c = 10 ∧ d = 11) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h (Pure.zero (a := 0) (b := 0) (c := 1) (d := 0)).B.C.B.A.D.D.C
  rcases w with r | ⟨r,⟨_,f⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩⟩
  · exfalso; omega
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex2 ⟨by omega,by omega,by omega,by omega⟩)
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (ex1 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex2 ⟨by omega,by omega,by omega,by omega⟩)
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · exact False.elim (ex2 ⟨by omega,by omega,by omega,by omega⟩)
  · rcases f with ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩ | ⟨f₁,f₂,f₃,f₄⟩
    · left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · right; right; right; right; left; exact ⟨by omega,by omega,by omega,by omega⟩
    · exact False.elim (ex0 ⟨by omega,by omega,by omega,by omega⟩)
    · right; right; right; right; right; exact ⟨by omega,by omega,by omega,by omega⟩

end Galaxy
