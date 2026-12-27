import Race

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

variable {S A : Finset V} {a b : V} {r : Equiv.Perm V}

theorem number_order : ∃ r : V ≃ Fin (Fintype.card V), ∀ i j, i < j → r i < r j := by
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact ⟨e.toEquiv, fun _ _ h => e.strictMono h⟩

theorem sorting (f : V → ℕ) : ∃ r : Equiv.Perm V, ∀ i j, f i < f j → r i < r j := by
  let back := Fintype.orderIsoFinOfCardEq V rfl
  let key : V → ℕ ×ₗ V := fun i => toLex (f i, i)
  have inj : Function.Injective key := fun i j h => congrArg (fun t => (ofLex t).2) h
  obtain ⟨forth,h⟩ := @number_order V _ (LinearOrder.lift' key inj)
  refine ⟨forth.trans back.toEquiv, fun i j hij => ?_⟩
  apply back.strictMono
  apply h i j
  change key i < key j
  exact Prod.Lex.left i j hij

structure Block (S : Finset V) (a b : V) (r : Equiv.Perm V) : Prop where
  ab : r a < r b
  before : ∀ i ∉ S, r i < r a
  after : ∀ i ∈ S, i ≠ a → i ≠ b → r b < r i

theorem block_exists (ha : a ∈ S) (hb : b ∈ S) (d : a ≠ b) :
    ∃ r : Equiv.Perm V, Block S a b r := by
  obtain ⟨r,h⟩ := sorting (fun i => if i ∈ S then
    (if i = a then 1 else if i = b then 2 else 3) else 0)
  refine ⟨r, h _ _ (by simp [ha, hb, d.symm]), fun i hi => h _ _ ?_,
    fun i hi xa xb => h _ _ ?_⟩
  · simp [ha, hi]
  simp [hb, hi, xa, xb, d.symm]

omit [Fintype V] in
theorem block_tail (h : Block S a b r) {i : V} (ia : i ≠ a) (ib : i ≠ b) :
    First (r * Equiv.swap a b) i A ↔ First r i A := by
  have e (j : V) : (r * Equiv.swap a b) i ≤ (r * Equiv.swap a b) j ↔ r i ≤ r j := by
    have f : r i ≤ r a ↔ r i ≤ r b := by
      by_cases hi : i ∈ S
      · have d := h.after i hi ia ib
        simp [not_le.mpr d, not_le.mpr (h.ab.trans d)]
      have d := h.before i hi
      simp [d.le, (d.trans h.ab).le]
    by_cases x : j = a
    · simp [Equiv.swap_apply_of_ne_of_ne ia ib, x, f]
    by_cases y : j = b
    · simp [Equiv.swap_apply_of_ne_of_ne ia ib, y, f]
    simp [Equiv.swap_apply_of_ne_of_ne ia ib, Equiv.swap_apply_of_ne_of_ne x y]
  unfold First
  exact forall_congr' fun j => forall_congr' fun _ => e j

omit [Fintype V] in
theorem block_change (z : Table V) (h : Block S a b r) (A : Finset V) :
    score z A r - score z A (r * Equiv.swap a b) =
    if A ⊆ S ∧ a ∈ A ∧ b ∈ A then z a A - z b A else 0 := by
  by_cases sub : A ⊆ S
  · by_cases ha : a ∈ A
    · have u : First r a A := by
        intro j hj
        by_cases ja : j = a
        · simp [ja]
        by_cases jb : j = b
        · simpa [jb] using h.ab.le
        exact (h.ab.trans (h.after j (sub hj) ja jb)).le
      rw [score_first z ha u]
      by_cases hb : b ∈ A
      · have v : First (r * Equiv.swap a b) b A := by
          rw [Equiv.swap_comm]
          exact (swap_iff hb ha).mpr u
        rw [score_first z hb v]
        simp [sub, ha, hb]
      have v : First (r * Equiv.swap a b) a A := by
        intro j hj
        by_cases ja : j = a
        · simp [ja]
        have jb : j ≠ b := fun q => hb (q ▸ hj)
        simpa [Equiv.swap_apply_of_ne_of_ne ja jb] using (h.after j (sub hj) ja jb).le
      rw [score_first z ha v]
      simp [hb]
    by_cases hb : b ∈ A
    · have v : First r b A := by
        intro j hj
        by_cases jb : j = b
        · simp [jb]
        exact (h.after j (sub hj) (fun q => ha (q ▸ hj)) jb).le
      have u : First (r * Equiv.swap a b) b A := by
        intro j hj
        by_cases jb : j = b
        · simp [jb]
        have ja : j ≠ a := fun q => ha (q ▸ hj)
        simpa [Equiv.swap_apply_of_ne_of_ne ja jb] using
          (h.ab.trans (h.after j (sub hj) ja jb)).le
      rw [score_first z hb v, score_first z hb u]
      simp [ha]
    by_cases e : A.Nonempty
    · obtain ⟨i,hi,l⟩ := A.exists_min_image r e
      have g := (block_tail h (i := i) (A := A) (fun q => ha (q ▸ hi)) (fun q => hb (q ▸ hi))).mpr l
      rw [score_first z hi l, score_first z hi g]
      simp [ha]
    simp [not_nonempty_iff_eq_empty.mp e, score]
  obtain ⟨j,hj,d⟩ := Set.not_subset.mp (show ¬ (A : Set V) ⊆ S from sub)
  obtain ⟨i,hi,l⟩ := A.exists_min_image r ⟨j,hj⟩
  have f := (l j hj).trans_lt (h.before j d)
  have g := (block_tail h (i := i) (A := A) (fun q => f.ne (congrArg r q))
    (fun q => (f.trans h.ab).ne (congrArg r q))).mpr l
  rw [score_first z hi l, score_first z hi g]
  simp [sub]

end Rescue
