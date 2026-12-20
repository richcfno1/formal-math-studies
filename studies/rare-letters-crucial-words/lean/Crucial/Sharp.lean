import Crucial.Finite

namespace Crucial

theorem classified (k : Nat) (hk : 2 ≤ k) (hu : k ≤ 8) : classify k = true := by
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8

variable {n : Nat} {w : Word n} {k : Nat} {L : Fin 4 → Fin n} {p : Fin 4 → Nat}

theorem Chain.rigid (h : Chain w k L p) (hk : 2 ≤ k) (hu : k ≤ 8) :
    k = 7 ∧ col w L p 0 = A ∧ col w L p 1 = B ∧ col w L p 2 = C := by
  have mem (i : Fin 4) (hi : i < 3) := h.member hk i k (h.cap hk i hi)
  have e := List.all_eq_true.mp (List.all_eq_true.mp (classified k hk hu)
    _ (mem 0 (by decide))) _ (mem 1 (by decide))
  rw [h.good, Bool.not_true, Bool.false_or] at e
  have f := List.all_eq_true.mp e _ (mem 2 (by decide))
  rw [h.good, h.good, Bool.and_self, Bool.not_true, Bool.false_or] at f
  exact of_decide_eq_true f

/-- A strict comparison in any coordinate fixes the weak order in all coordinates. -/
theorem Chain.align (h : Chain w k L p) (i j l r : Fin 4) (t s : Nat)
    (ht : 0 < t) (tk : t ≤ k) (hs : 0 < s) (sk : s ≤ k)
    (hlt : t * (col w L p l).get i - delta i l < s * (col w L p l).get j - delta j l) :
    t * (col w L p r).get i - delta i r ≤ s * (col w L p r).get j - delta j r := by
  simp only [col_get] at *
  have gt := h.tally i l ht tk
  have gs := h.tally j l hs sk
  have at' := h.tally i r ht tk
  have as' := h.tally j r hs sk
  cases Nat.le_total (t*p i-1) (s*p j-1) with
  | inl hle => have := freq_mono w.reverse (L r) hle; omega
  | inr hle => have := freq_mono w.reverse (L l) hle; omega

/-- The final column cannot have final entry below 12, and at 12 is fully forced. -/
theorem Chain.last (h : Chain w 7 L p) :
    12 ≤ mult w L p 3 3 ∧
    (mult w L p 3 3 = 12 → col w L p 3 = ⟨2,6,11,12⟩) := by
  obtain ⟨_,hA,hB,hC⟩ := h.rigid (by decide) (by decide)
  have e1 := h.align 1 2 0 3 7 4 (by decide) (by decide) (by decide) (by decide)
    (by rw [hA]; decide)
  have e2 := h.align 3 1 1 3 3 6 (by decide) (by decide) (by decide) (by decide)
    (by rw [hB]; decide)
  have e3 := h.align 0 3 2 3 5 1 (by decide) (by decide) (by decide) (by decide)
    (by rw [hC]; decide)
  have e4 := h.align 3 0 0 3 1 6 (by decide) (by decide) (by decide) (by decide)
    (by rw [hA]; decide)
  have e5 := h.ordered (by decide) 2 3 3 (by decide)
  simp only [col_get] at e1 e2 e3 e4
  have d0 : delta 0 3 = 0 := by decide
  have d1 : delta 1 3 = 0 := by decide
  have d2 : delta 2 3 = 0 := by decide
  have d3 : delta 3 3 = 1 := by decide
  simp only [d0,d1,d2,d3] at e1 e2 e3 e4 e5
  have l1 : 8 ≤ mult w L p 3 3 := by omega
  have l2 : 2 ≤ mult w L p 0 3 := by omega
  have l3 : 11 ≤ mult w L p 3 3 := by omega
  have l4 : 6 ≤ mult w L p 1 3 := by omega
  constructor
  · omega
  · intro hh
    simp only [col, Column.mk.injEq]
    omega

theorem four_counts (w : Word n) (L : Fin 4 → Fin n) (hi : ∀ i j, L i = L j → i = j) :
    w.count (L 0) + w.count (L 1) + w.count (L 2) + w.count (L 3) ≤ w.length := by
  induction w with
  | nil => simp
  | cons x v ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    have ne (i j : Fin 4) (h : i ≠ j) (e : x = L i) : x ≠ L j :=
      fun f => h (hi _ _ (e.symm.trans f))
    by_cases a : x = L 0
    · simp only [ite_eq_left a, ite_eq_right (ne 0 1 (by decide) a),
        ite_eq_right (ne 0 2 (by decide) a), ite_eq_right (ne 0 3 (by decide) a)]
      omega
    by_cases b : x = L 1
    · simp only [ite_eq_right a, ite_eq_left b, ite_eq_right (ne 1 2 (by decide) b),
        ite_eq_right (ne 1 3 (by decide) b)]
      omega
    by_cases c : x = L 2
    · simp only [ite_eq_right a, ite_eq_right b, ite_eq_left c, ite_eq_right (ne 2 3 (by decide) c)]
      omega
    simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c]
    split <;> omega

theorem Chain.bound (h : Chain w 7 L p) : 188 ≤ w.length := by
  obtain ⟨_,hA,hB,hC⟩ := h.rigid (by decide) (by decide)
  have ga := h.total (by decide) 0
  have gb := h.total (by decide) 1
  have gc := h.total (by decide) 2
  have gd := h.total (by decide) 3
  change 7 * (col w L p 0).d ≤ w.count (L 0) + 0 at ga
  change 7 * (col w L p 1).d ≤ w.count (L 1) + 0 at gb
  change 7 * (col w L p 2).d ≤ w.count (L 2) + 0 at gc
  change 7 * mult w L p 3 3 ≤ w.count (L 3) + 1 at gd
  rw [hA] at ga
  rw [hB] at gb
  rw [hC] at gc
  simp only [A,B,C] at ga gb gc
  have := h.last.1
  have := four_counts w L h.inj
  omega

end Crucial
