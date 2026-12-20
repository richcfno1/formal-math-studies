import Labels

namespace Magic

abbrev Cell := ℕ × ℕ

def base (p : Cell) (q : ℕ) := p.1*q+p.2

def Plan {α β : Type} (a : α → Cell) (b : β → Cell) (m n : ℕ) :=
  (∀ x, (a x).1 < m ∧ (a x).2 ≤ n) ∧
  (∀ x, (b x).1 ≤ m ∧ (b x).2 < n) ∧
  (∀ x y, x ≠ y →
    ((a x).1 < (a y).1 ∧ (a x).2 ≤ (a y).2) ∨
    ((a y).1 < (a x).1 ∧ (a y).2 ≤ (a x).2)) ∧
  (∀ x y, x ≠ y →
    ((b x).1 ≤ (b y).1 ∧ (b x).2 < (b y).2) ∨
    ((b y).1 ≤ (b x).1 ∧ (b y).2 < (b x).2)) ∧
  (∀ x y, ((a x).1 < (b y).1 ∧ (a x).2 ≤ (b y).2) ∨
          ((b y).1 ≤ (a x).1 ∧ (b y).2 < (a x).2))

variable {m n q : ℕ} {α β : Type} {a : α → Cell} {b : β → Cell}

instance [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (a : α → Cell)
    (b : β → Cell) (m n : ℕ) : Decidable (Plan a b m n) := by
  unfold Plan
  infer_instance

theorem longBefore {p z : Cell} (x : Fin q) (u : p.1 < z.1) (v : p.2 ≤ z.2) :
    base p q + x.val < base z q := by
  have h := Nat.mul_le_mul_right q (show p.1+1 ≤ z.1 from u)
  rw [Nat.add_mul,one_mul] at h
  unfold base
  omega

theorem shortBefore {p z : Cell} (q : ℕ) (u : p.1 ≤ z.1) (v : p.2 < z.2) :
    base p q < base z q := by
  have := Nat.mul_le_mul_right q u
  unfold base
  omega

def insertAt (a : α → Cell) (b : β → Cell) (q : ℕ) : ((α × Fin q) ⊕ β) → ℕ
  | .inl (x,j) => base (a x) q + j.val
  | .inr y => base (b y) q

theorem disjoint (p : Plan a b m n) (x : α) (j : Fin q) (y : β) :
    base (a x) q + j.val ≠ base (b y) q := by
  rcases p.2.2.2.2 x y with h|h
  · exact (longBefore j h.1 h.2).ne
  have := shortBefore q h.1 h.2
  omega

theorem planRank (p : Plan a b m n) (q : ℕ) :
    Rank (m*q+n) (insertAt a b q) := by
  have w0 := p
  obtain ⟨u,v,w,z,_⟩ := w0
  constructor
  · rintro (⟨x,j⟩|y)
    · exact longBefore (p:=a x) (z:=(m,n)) j (u x).1 (u x).2
    exact shortBefore (p:=b y) (z:=(m,n)) q (v y).1 (v y).2
  rintro (⟨x,j⟩|x) (⟨y,k⟩|y) h <;> simp only [insertAt] at h
  · by_cases e : x=y
    · subst y
      have := Fin.ext (Nat.add_left_cancel h)
      rw [this]
    rcases w x y e with g | g
    · have := longBefore j g.1 g.2; omega
    have := longBefore k g.1 g.2; omega
  · exact (disjoint p x j y h).elim
  · exact (disjoint p y k x h.symm).elim
  by_cases e : x=y
  · rw [e]
  rcases z x y e with g|g
  · exact ((shortBefore q g.1 g.2).ne h).elim
  exact ((shortBefore q g.1 g.2).ne h.symm).elim

end Magic
