import Letters

namespace Reversal

theorem missed {a b : Fin 3} {r s : ℕ} (h : emit a r = emit b s) (bad : a ≠ b) :
    (r = s ∧ r < 2) ∨ (r ≠ s ∧ 2 ≤ r ∧ 2 ≤ s) := by
  have hh := aligned h
  unfold Matches at hh
  by_cases e : r = s
  · subst s
    exact Or.inl ⟨rfl,lt_of_not_ge fun g => bad (same g h)⟩
  exact Or.inr ⟨e,hh.resolve_left e⟩

theorem misread {L : Layout} {a b : Fin 3} {p q : ℕ}
    (h0 : emit a (slot L p) = emit b (slot L q))
    (h1 : emit a (slot L (p+1)) = emit b (slot L (q+1)))
    (h2 : emit a (slot L (p+2)) = emit b (slot L (q+2)))
    (bad : a ≠ b) :
    slot L p ≠ slot L q ∧ 2 ≤ slot L p ∧
      slot L (p+2) = 1 ∧ slot L (q+2) = 1 := by
  have s := missed h0 bad
  have t := missed h1 bad
  have v := missed h2 bad
  have x := slot_adj L p
  have y := slot_adj L q
  have x' := slot_adj L (p+1)
  have y' := slot_adj L (q+1)
  unfold Adj at x y x' y'
  simp only [Nat.add_assoc, Nat.reduceAdd] at x' y'
  omega

/-- A comparison that contains four positions identifies the colour.
Three suffice at the first or last block marker, or for exact alignment. -/
theorem decode {L : Layout} {a b : Fin 3} {p q m : ℕ} (hm : 3 ≤ m)
    (h : ∀ j < m, emit a (slot L (p+j)) = emit b (slot L (q+j)))
    (cover : 4 ≤ m ∨ p = 0 ∨ q+3 = width L ∨ p = q) : a = b := by
  by_contra bad
  have t := misread (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) bad
  rcases cover with h4|hp|hq|hpq
  · have x := slot_adj L (p+2)
    have y := slot_adj L (q+2)
    unfold Adj at x y
    simp only [Nat.add_assoc, Nat.reduceAdd] at x y
    apply bad
    have k : slot L (p+3) = 2 := by rw [t.2.2.1] at x; omega
    have l : slot L (q+3) = 2 := by rw [t.2.2.2] at y; omega
    have e := h 3 h4
    rw [k,l] at e
    exact same le_rfl e
  · rw [hp,slot_first] at t
    omega
  · have := slot_last L
    rw [show q+2=width L-1 by omega] at t
    omega
  · rw [hpq] at t
    omega

end Reversal
