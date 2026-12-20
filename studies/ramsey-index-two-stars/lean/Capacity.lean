import Tails

/-! Sort the capacities using only genuine symmetries of the colored bins
except during the pure packing argument. -/
namespace Galaxy
variable {k a b c d : ℕ}

theorem sorted {P : ℕ → ℕ → ℕ → ℕ → Prop} (f : Front k P)
    (u : b ≤ a) (v : d ≤ a) (w : c ≤ d) (e : a+b+c+d = tri k+1)
    (h : ¬ Pure k a b c d) : P b c d a ∨ P c b d a ∨ P c d b a := by
  rcases le_total b c with r|r
  · exact Or.inl (f r w v (by omega) (fun q => h q.cd.bc.ab))
  rcases le_total b d with t|t
  · exact Or.inr (Or.inl (f r t v (by omega) (fun q => h q.cd.bc.ab.bc)))
  exact Or.inr (Or.inr (f w t u (by omega) (fun q => h q.cd.bc.ab.cd.bc)))

theorem oriented (m : 4 ≤ k) (u : b ≤ a) (v : d ≤ a) (w : c ≤ d)
    (e : a+b+c+d = tri k+1) : Fits k a b c d := by
  by_cases h : Pure k a b c d
  · exact h.fits
  rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k by omega) with rfl|rfl|rfl|q
  · exact special4 (sorted front4 u v w e h)
  · exact special5 (sorted front5 u v w e h)
  · exact special6 (sorted front6 u v w e h)
  · exact long q e (sorted (stable q) u v w e h)

theorem ordered (m : 4 ≤ k) (u : b ≤ a) (w : c ≤ d)
    (e : a+b+c+d = tri k+1) : Fits k a b c d := by
  rcases le_total d a with v|v
  · exact oriented m u v w e
  exact (oriented (b := c) (c := b) m w v u (by omega)).ab.cd.flip

theorem one_spare (m : 4 ≤ k) (e : a+b+c+d = tri k+1) : Fits k a b c d := by
  rcases le_total b a with u|u <;> rcases le_total c d with w|w
  · exact ordered m u w e
  · exact (ordered m u w (by omega)).cd
  · exact (ordered m u w (by omega)).ab
  · exact (ordered m u w (by omega)).ab.cd

theorem fit (m : 4 ≤ k) (e : tri k < a+b+c+d) : Fits k a b c d := by
  let t := tri k + 1
  let a' := min t a
  let b' := min (t-a') b
  let c' := min (t-a'-b') c
  let d' := t-a'-b'-c'
  have q : a'+b'+c'+d' = tri k+1 := by unfold d' c' b' a' t; omega
  exact (one_spare m q).raise (min_le_right ..) (min_le_right ..) (min_le_right ..)
    (by unfold d' c' b' a' t; omega)

theorem three_spare (e : tri k + 3 ≤ a+b+c+d) : Pure k a b c d := by
  induction k generalizing a b c d with
  | zero => exact .zero
  | succ k ih =>
    have l : 4*k < tri (k+1)+3 := by
      have := tri_formula (k+1)
      nlinarith [sq_nonneg (2*k-5:ℤ)]
    rw [tri_step] at e l
    rcases (show k+1 ≤ a ∨ k+1 ≤ b ∨ k+1 ≤ c ∨ k+1 ≤ d by omega) with p|p|p|p
    · simpa [Nat.sub_add_cancel p] using
        (ih (a := a-(k+1)) (b := b) (c := c) (d := d) (by omega)).A
    · simpa [Nat.sub_add_cancel p] using
        (ih (a := a) (b := b-(k+1)) (c := c) (d := d) (by omega)).B
    · simpa [Nat.sub_add_cancel p] using
        (ih (a := a) (b := b) (c := c-(k+1)) (d := d) (by omega)).C
    · simpa [Nat.sub_add_cancel p] using
        (ih (a := a) (b := b) (c := c) (d := d-(k+1)) (by omega)).D

end Galaxy
