import Moves

namespace PassThreshold
noncomputable section
open scoped Classical

variable {m n a b t : ℕ} {X Y : List ℕ} {p q : Bool}

/-- The last stone ends the game, including at cutoff zero. -/
def gate (m : ℕ) (X : List ℕ) : Prop := m ≤ X.sum ∧ 0 < X.sum

abbrev Move (m : ℕ) := Legal (gate m)
abbrev P (m : ℕ) := Lost (gate m)

theorem P_iff : P m X p ↔ ∀ Y q, Move m X p Y q → ¬ P m Y q := Lost_iff

def Predict (m : ℕ) (X : List ℕ) (p : Bool) : Prop :=
  (p = false ∧ nim X = 0) ∨
  (p = true ∧ X.sum < m ∧ nim X = 0) ∨
  (p = true ∧ m ≤ X.sum ∧ nim X = 1)

def Valid (n m : ℕ) : Prop :=
  ∀ X : List ℕ, X.length = n → ∀ p, P m X p ↔ Predict m X p

/-- A zero-xor vector with distinguished entry a and remaining list Z
is equivalently described by a = nim Z. -/
def Boundary (n m : ℕ) : Prop :=
  ∀ (a : ℕ) (Z : List ℕ), Z.length + 1 = n → a = nim Z →
    (a + Z.sum + 1 = m → a % 2 = 1) ∧
    (a + Z.sum = m → a % 2 = 0)

theorem separated (B : Boundary n m) (len : X.length = n)
    (h : Predict m X p) (v : Move m X p Y q) : ¬ Predict m Y q := by
  intro f
  rcases v with ⟨c, rfl⟩ | ⟨rfl, rfl, rfl, l, _⟩
  · have lt := c.sum_lt
    have ne := c.nim_ne
    unfold Predict at h f
    cases q
    · simp at h f
      omega
    · simp at h f
      have u : nim X = 1 := by omega
      have z : nim Y = 0 := by omega
      obtain ⟨a,b,Z,small,d,s,r,e,g,_⟩ := c.isolate
      rw [e, xor_eq, Nat.xor_comm 1] at u
      rw [g, xor_eq, Nat.zero_xor] at z
      have bnd := (B b Z (by omega) z).1
      have t := toggle (nim Z)
      split at t <;> omega
  · simp [Predict] at h f
    omega

theorem shifted (B : Boundary n m) (len : X.length = n) (c : Cut X Y)
    (ne : nim X ≠ 1) (z : nim Y = 0) (hi : m ≤ Y.sum) :
    ∃ W, Cut X W ∧ m ≤ W.sum ∧ nim W = 1 := by
  obtain ⟨a,b,Z,small,d,_,r,e,g,alt⟩ := c.isolate
  rw [g, xor_eq, Nat.zero_xor] at z
  rw [Ne, e, xor_eq, Nat.xor_comm 1] at ne
  have bnd := (B b Z (by omega) z).2
  have t := toggle (nim Z)
  have l : nim Z ^^^ 1 < a := by split at t <;> omega
  obtain ⟨W, cw, s, f⟩ := alt _ l
  refine ⟨W, cw, ?_, ?_⟩
  · split at t <;> omega
  · rw [f, Nat.xor_comm (nim Z) 1, xor_cancel]

theorem accessible (hm : 0 < m) (B : Boundary n m) (len : X.length = n)
    (h : ¬ Predict m X p) : ∃ Y q, Move m X p Y q ∧ Predict m Y q := by
  by_cases z : nim X = 0
  · have tp : p = true := by cases p <;> simp_all [Predict]
    have hi : m ≤ X.sum := by
      simp [Predict, tp, z] at h
      exact h
    exact ⟨X, false, .inr ⟨tp, rfl, rfl, hi, by omega⟩, .inl ⟨rfl,z⟩⟩
  obtain ⟨Y, c, y⟩ := reach X 0 (by omega)
  by_cases hy : Predict m Y p
  · exact ⟨Y, p, .inl ⟨c, rfl⟩, hy⟩
  have tp : p = true := by cases p <;> simp_all [Predict]
  have hi : m ≤ Y.sum := by
    simp [Predict, tp, y] at hy
    exact hy
  have ne : nim X ≠ 1 := fun one =>
    h (.inr (.inr ⟨tp, by have := c.sum_lt; omega, one⟩))
  obtain ⟨W,cw,hw,e⟩ := shifted B len c ne y hi
  exact ⟨W, p, .inl ⟨cw, rfl⟩, .inr (.inr ⟨tp, hw,e⟩)⟩

theorem sufficient (hm : 0 < m) (B : Boundary n m) : Valid n m := by
  intro X len p
  induction h : X.sum + p.toNat using Nat.strongRecOn generalizing X p with
  | ind k ih =>
    rw [P_iff]
    constructor
    · intro hp
      apply Classical.byContradiction
      intro hneg
      obtain ⟨Y, q, v, hy⟩ := accessible hm B len hneg
      exact hp Y q v ((ih _ (h ▸ v.lt) Y (v.len.trans len) q rfl).mpr hy)
    · intro hpred Y q v hp
      exact separated B len hpred v ((ih _ (h ▸ v.lt) Y (v.len.trans len) q rfl).mp hp)

theorem no_target (e : a = nim X) (odd : a % 2 = 1) (w : a + X.sum = m)
    (b : ℕ) : ¬ Predict m (b :: X) true := by
  simp [Predict, nim]
  have t := toggle (nim X)
  rw [xor_eq, Nat.zero_xor, xor_eq, Nat.xor_comm 1]
  split at t <;> omega

theorem necessary (ok : Valid n m) : Boundary n m := by
  intro a Z l e
  constructor
  · intro w
    by_cases h : a % 2 = 1
    · exact h
    have t := toggle (nim Z)
    have u : Predict m ((a+1) :: Z) true := by
      refine .inr (.inr ⟨rfl, by rw [List.sum_cons]; omega, ?_⟩)
      rw [nim, xor_eq, Nat.xor_comm 1]
      split at t <;> omega
    have d : Predict m (a :: Z) true := by
      refine .inr (.inl ⟨rfl, by rw [List.sum_cons]; omega, ?_⟩)
      rw [nim, e, Nat.xor_self]
    have hu := (ok ((a+1) :: Z) l true).mpr u
    have hd := (ok (a :: Z) l true).mpr d
    exact False.elim (P_iff.mp hu _ _ (.inl ⟨.head _ (Nat.lt_succ_self a),rfl⟩) hd)
  · intro w
    by_cases odd : a % 2 = 1
    · let A := m + 2
      have hp : P m (A :: Z) true := by
        rw [P_iff]
        intro Y q v y
        have d := (ok _ (v.len.trans l) q).mp y
        rcases v with ⟨c, rfl⟩ | ⟨_, rfl, rfl, _⟩
        · cases c with
          | head Z lt => exact no_target e odd w _ d
          | @tail _ _ R h =>
            have lt := h.sum_lt
            have le := nim_le R
            simp [Predict, nim] at d
            rw [xor_eq, Nat.zero_xor, xor_eq] at d
            have := xor_le 1 (nim R)
            unfold A at *
            omega
        · simp [Predict, nim] at d
          rw [xor_eq, Nat.zero_xor] at d
          unfold A at *
          omega
      exact False.elim (no_target e odd w A ((ok (A :: Z) l true).mp hp))
    · omega

theorem criterion (hm : 0 < m) : Valid n m ↔ Boundary n m :=
  ⟨necessary, sufficient hm⟩

end
end PassThreshold
