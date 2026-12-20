import Seed

/-! Attach a square to the marked vertex. The next mark is opposite the
previous mark unless the flag is true, in which case it is adjacent. -/
namespace Squares.Mark
variable (S : Mark)

abbrev New (S : Mark) := S.G.V ⊕ Fin 3

def nextAdj : S.New → S.New → Bool
  | .inl x, .inl y => S.G.adj x y
  | .inl x, .inr i | .inr i, .inl x => i != 1 && @decide (x = S.root) (S.eq _ _)
  | .inr i, .inr j => (i == 1) != (j == 1)

abbrev more : Graph where
  V := S.New
  finite := inferInstanceAs (Fintype (S.G.V ⊕ Fin 3))
  adj := S.nextAdj
  symm := by
    rintro (x|i) (y|j)
    · exact S.G.symm x y
    · rfl
    · rfl
    · change ((i == 1) != (j == 1)) = ((j == 1) != (i == 1))
      revert i j
      decide
  loopless := by
    rintro (x|i)
    · exact S.G.loopless x
    · simp [nextAdj]

abbrev step (bend : Bool) : Mark where
  G := S.more
  eq := by letI := S.eq; exact inferInstanceAs (DecidableEq (S.G.V ⊕ Fin 3))
  root := Sum.inr (if bend then 0 else 1)

def old : Induced S.G S.more := ⟨Sum.inl,Sum.inl_injective,fun _ _ => rfl⟩

abbrev a : S.New := Sum.inl S.root
abbrev b : S.New := Sum.inr 0
abbrev c : S.New := Sum.inr 1
abbrev d : S.New := Sum.inr 2

theorem side (x : S.G.V) (i : Fin 3) : S.more.adj (Sum.inl x) (Sum.inr i) ↔
    i ≠ 1 ∧ x = S.root := by
  simp [nextAdj]

variable {S} {D : Type}

theorem turns (u : S.Active) (M : Model S.more D) :
    M.Turn S.d S.a S.b ∧ M.Turn S.a S.b S.c ∧ M.Turn S.b S.c S.d := by
  obtain ⟨p,q,e⟩ := u (M.pull S.old)
  have j : M.Turn (.inl p) S.a (.inl q) := e
  have l : ¬M.Same S.a S.c := j.separate rfl rfl
  have h : M.Turn S.a S.b S.c := Model.turn l
    ((S.side S.root 0).mpr ⟨by decide,rfl⟩) rfl
  have w : M.Turn S.b S.c S.d := h.rotate (by simp [b,d])
    ((S.side S.root 2).mpr ⟨by decide,rfl⟩) rfl
  have t := h.flip.rotate (w := S.d) (by simp [b,d]) rfl
    ((S.side S.root 2).mpr ⟨by decide,rfl⟩)
  exact ⟨t.flip,h,w⟩

theorem active_step (u : S.Active) (bend : Bool) : (S.step bend).Active := by
  intro D M
  obtain ⟨_,h,w⟩ := turns u M
  cases bend
  · exact w.busy
  · exact h.busy

theorem clean_old (u : S.Active) (M : Model S.more D) :
    (M.pull S.old).Clean S.root := by
  intro x q
  by_contra h
  have e : S.more.adj S.d (.inl x) = false := by
    rw [S.more.symm]
    exact Bool.eq_false_iff.mpr (fun k => h ((S.side x 2).mp k).2)
  have f : S.more.adj S.b (.inl x) = false := by
    rw [S.more.symm]
    exact Bool.eq_false_iff.mpr (fun k => h ((S.side x 0).mp k).2)
  apply (turns u M).1.separate e f
  exact q.imp Eq.symm Eq.symm

theorem dirty_bend (u : S.Active) (M : Model S.more D) : ¬M.Clean S.b := by
  obtain ⟨p,q,e⟩ := u (M.pull S.old)
  have z : M.Turn (.inl p) S.a (.inl q) := e
  have x := (M.adj S.a S.b).mp ((S.side S.root 0).mpr ⟨by decide,rfl⟩)
  intro c
  have n := c (.inl p)
  have m := c (.inl q)
  unfold Model.Turn at z
  unfold b at x n m
  grind

end Squares.Mark
