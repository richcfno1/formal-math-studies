import Uniform

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {a b : V} {r : Equiv.Perm V}

def Front (r : Equiv.Perm V) (a b : V) : Prop :=
  r a < r b ∧ ∀ c, c ≠ a → c ≠ b → r b < r c

theorem front_exists (h : a ≠ b) : ∃ r : Equiv.Perm V, Front r a b := by
  let x := univ.min' (show (univ : Finset V).Nonempty from ⟨a, mem_univ _⟩)
  let f := Equiv.swap a x
  have fa : f a = x := Equiv.swap_apply_left a x
  have fb : f b ≠ x := fa ▸ f.injective.ne h.symm
  let s := univ.erase x
  have sn : s.Nonempty := ⟨f b, mem_erase.mpr ⟨fb, mem_univ _⟩⟩
  let y := s.min' sn
  have yx : y ≠ x := (mem_erase.mp (s.min'_mem sn)).1
  let g := (Equiv.swap (f b) y) * f
  have ga : g a = x := by simp [g, fa, Equiv.swap_apply_of_ne_of_ne fb.symm yx.symm]
  have gb : g b = y := by simp [g]
  refine ⟨g, ?_, fun c ca cb => ?_⟩
  · rw [ga, gb]
    exact lt_of_le_of_ne (min'_le _ _ (mem_univ y)) yx.symm
  have z : g c ≠ x := ga ▸ g.injective.ne ca
  exact lt_of_le_of_ne (gb ▸ min'_le s (g c) (mem_erase.mpr ⟨z, mem_univ _⟩))
    (g.injective.ne cb.symm)

omit [Fintype V] in
theorem tail_equal (h : Front r a b) (i j : V) (ha : i ≠ a) (hb : i ≠ b) :
    earlier i j (r * Equiv.swap a b) = earlier i j r := by
  have x := h.2 i ha hb
  have y := h.1.trans x
  by_cases e : j = a
  · simp [earlier, Equiv.swap_apply_of_ne_of_ne ha hb, e, x, y]
  by_cases d : j = b
  · simp [earlier, Equiv.swap_apply_of_ne_of_ne ha hb, d, x, y]
  simp [earlier, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne e d]

omit [Fintype V] in
theorem front_compare (h : Front r a b) (i j : V) :
    earlier i j (r * Equiv.swap a b) - earlier i j r =
    (if i = a then if j = b then 1 else 0 else 0) -
    (if i = b then if j = a then 1 else 0 else 0) := by
  have ab : a ≠ b := fun e => h.1.ne (congrArg r e)
  by_cases e : i = a <;> by_cases f : i = b
  · exact (ab (e.symm.trans f)).elim
  · subst i
    by_cases x : j = a
    · simp [x, earlier, ab]
    by_cases y : j = b
    · simp [y, earlier, ab, h.1, not_lt.mpr h.1.le]
    have u := h.2 j x y
    simp [y, ab, earlier, Equiv.swap_apply_of_ne_of_ne x y,
      not_lt.mpr u.le, not_lt.mpr (h.1.trans u).le]
  · subst i
    by_cases x : j = a
    · simp [x, earlier, ab.symm, h.1, not_lt.mpr h.1.le]
    by_cases y : j = b
    · simp [y, earlier, ab.symm]
    have u := h.2 j x y
    simp [x, ab.symm, earlier, Equiv.swap_apply_of_ne_of_ne x y,
      not_lt.mpr u.le, not_lt.mpr (h.1.trans u).le]
  simp [e, f, tail_equal h i j e f]

omit [Fintype V] in
theorem front_last (h : Front r a b) (i j k : V) :
    last i j k (r * Equiv.swap a b) = last i j k r := by
  by_cases e : i = a ∨ i = b
  · have d (l : V) (la : l ≠ a) (lb : l ≠ b) :
        earlier i l (r * Equiv.swap a b) = 0 ∧ earlier i l r = 0 := by
      have u := h.2 l la lb
      rcases e with x|x <;> simp [x, earlier, Equiv.swap_apply_of_ne_of_ne la lb,
        not_lt.mpr u.le, not_lt.mpr (h.1.trans u).le]
    by_cases t : j ≠ a ∧ j ≠ b
    · simp [last, (d j t.1 t.2).1, (d j t.1 t.2).2]
    by_cases w : k ≠ a ∧ k ≠ b
    · simp [last, (d k w.1 w.2).1, (d k w.1 w.2).2]
    have l : i = j ∨ i = k ∨ j = k := by grind
    rcases l with l|l|l <;> simp [last, off, earlier, l]
  have z := not_or.mp e
  simp [last, tail_equal h i j z.1 z.2, tail_equal h i k z.1 z.2]

end Rescue
