import Atoms

/-! A pair of switched reports with two auxiliary rows. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Classical

noncomputable def label (i : V) : ℕ := (Fintype.equivFin V i).val

theorem label_inj : Function.Injective (label (V := V)) :=
  fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e)

-- A single designated bridge may outrank the second internal option.
noncomputable def score (x y z j : V) : ℕ :=
  if j = x then 0 else if j = y then 2 else if j = z then 1 else label j + 3

theorem score_strict (x y z : V) : Function.Injective (score x y z) := by
  intro i j e
  unfold score at e
  split_ifs at e <;> first | omega | exact label_inj (by omega) | subst_vars; rfl

theorem fixed_outside {x y z j : V} (hx : j ≠ x) (hy : j ≠ y) (hz : j ≠ z) :
    ¬ Moves (score x y z) (score y x z) j := by
  intro e
  apply e
  intro k
  simp only [score, hx, hy, hz, ↓reduceIte]
  split_ifs <;> omega

theorem score_top (x y z j : V) : score x y z x ≤ score x y z j := by simp [score]

theorem bridge_wins {x y z : V} (ne : y ≠ x) (hx : z ≠ x) (hy : z ≠ y) :
    score x y z z < score x y z y := by simp [score, ne, hx, hy]

noncomputable def left (p q : Equiv.Perm V) (r : V → V) (i : V) := score (p i) (q i) (r i)

theorem strict_left (p q : Equiv.Perm V) (r : V → V) : Strict (left p q r) :=
  fun _ => score_strict _ _ _

theorem poles (p q : Equiv.Perm V) (r s : V → V) : Stable (left p q r) (left q.symm p.symm s) p ∧
    Stable (left p q r) (left q.symm p.symm s) q :=
  ⟨fun _ _ => Or.inl (score_top _ _ _ _), fun _ _ => Or.inr (score_top _ _ _ _)⟩

variable {p q : Equiv.Perm V} {a b i : V}

noncomputable def twist (p : Equiv.Perm V) (a b : V) := (Equiv.swap a b).trans p

omit [Fintype V] in
theorem twist_out (p : Equiv.Perm V) (ha : i ≠ a) (hb : i ≠ b) :
    twist p a b i = p i := by simp [twist,Equiv.swap_apply_of_ne_of_ne ha hb]

omit [Fintype V] in
theorem fixed_col (ha : p a = q a) (hb : p b = q b) :
    (twist q a b).symm (p a) = (twist p a b).symm (p a) ∧
    (twist q a b).symm (p b) = (twist p a b).symm (p b) := by
  simp [twist, show q.symm (p a) = a by rw [ha]; simp, show q.symm (p b) = b by rw [hb]; simp]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem atom_exchange (ha : p a = q a) (hb : p b = q b) (w : K) :
    pair p (twist q a b) w = pair q (twist p a b) w := by
  funext i j
  by_cases e : i = a
  · subst i
    simp [pair, atom, twist, ha, hb]
  by_cases f : i = b
  · subst i
    simp [pair, atom, twist, ha, hb]
  simp [pair, atom, twist_out _ e f, add_comm]

end Marriage
