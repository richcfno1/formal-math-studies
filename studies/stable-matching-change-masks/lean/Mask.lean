import Bridge

/-! Locating every simultaneous movement in the prescribed mask. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Classical

-- The two profiles differ by interchanging p and q throughout these definitions.
noncomputable def worker (p q : Equiv.Perm V) (a b j : V) :=
  left p (twist q a b) (fun r => if r = a then j else p a)

noncomputable def firm (p q : Equiv.Perm V) (a b i : V) :=
  left (twist q a b).symm p.symm (fun j => if j = p a then i else a)

variable {p q : Equiv.Perm V} {a b i : V}

theorem no_move_agree (ha : p a = q a) (hb : p b = q b)
    {r j : V} (h : p r = q r) :
    ¬ Moves (worker p q a b i r) (worker q p a b i r) j := by
  have et : twist q a b r = twist p a b r := by
    by_cases e : r = a
    · subst r
      simp [twist,hb]
    by_cases eb : r = b
    · subst r
      simp [twist,ha]
    rw [twist_out _ e eb,twist_out _ e eb,h]
  simp [Moves,worker,left,et,h,ha]

theorem no_move_col (ha : p a = q a) (hb : p b = q b) (r : V) :
    ¬ Moves (firm p q a b i (p a)) (firm q p a b i (p a)) r ∧
    ¬ Moves (firm p q a b i (p b)) (firm q p a b i (p b)) r := by
  have e := fixed_col ha hb
  have ca : q.symm (p a) = a := by rw [ha]; simp
  have cb : q.symm (p b) = b := by rw [hb]; simp
  simp only [Moves,firm,left,e.1,e.2,ca,cb,p.symm_apply_apply]
  simp [ha]

theorem mask_bound {M : V → V → Prop} (ha : p a = q a) (hb : p b = q b)
    (allowed : ∀ r, p r ≠ q r → M r (p r) ∧ M r (q r)) (i d : V) :
    ∀ r j, Mutual (worker p q a b d) (firm p q a b i)
      (worker q p a b d) (firm q p a b i) r j → M r j := by
  intro r j e
  have aj : j ≠ p a := fun eq => (no_move_col (i := i) ha hb r).1 (eq ▸ e.2)
  have ne : p r ≠ q r := fun eq => no_move_agree ha hb eq e.1
  have ar : r ≠ a := fun eq => ne (eq ▸ ha)
  have br : r ≠ b := fun eq => ne (eq ▸ hb)
  by_cases hp : j = p r
  · exact hp ▸ (allowed r ne).1
  by_cases hq : j = q r
  · exact hq ▸ (allowed r ne).2
  have hh := e.1
  simp only [worker, left, ar, ↓reduceIte,
    twist_out _ ar br, ← ha] at hh
  exact (fixed_outside hp hq aj hh).elim

end Marriage
