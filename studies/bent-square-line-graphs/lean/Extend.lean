import Attach

/-! Realizing another cyclic square. Its two new digraph vertices can be
represented by the two elements of Bool. -/
namespace Squares.Mark
variable {S : Mark} {D : Type} (M : Model S.G D)

def tail : S.New → D ⊕ Bool
  | .inl x => .inl (M.t x)
  | .inr i => ![Sum.inl (M.h S.root), Sum.inr false, Sum.inr true] i

def head : S.New → D ⊕ Bool
  | .inl x => .inl (M.h x)
  | .inr i => ![Sum.inr false, Sum.inr true, Sum.inl (M.t S.root)] i

theorem distinct (x y : S.New) :
    tail M x = tail M y → head M x = head M y → x = y := by
  rcases x with x|i <;> rcases y with y|j
  · simpa [tail,head] using M.unique x y
  · fin_cases j <;> simp [tail,head]
  · fin_cases i <;> simp [tail,head]
  · fin_cases i <;> fin_cases j <;> simp [tail,head]

theorem oriented (x y : S.New) :
    head M x = tail M y → head M y ≠ tail M x := by
  rcases x with x|i <;> rcases y with y|j
  · simpa [tail,head] using M.orient x y
  · fin_cases j <;> simp [tail,head]
  · fin_cases i <;> simp [tail,head]
  · fin_cases i <;> fin_cases j <;> simp [tail,head]

theorem mixed (u : M.Clean S.root) (x : S.G.V) (i : Fin 3) :
    S.more.adj (.inl x) (.inr i) ↔
    head M (.inl x) = tail M (.inr i) ∨ head M (.inr i) = tail M (.inl x) := by
  rw [side]
  fin_cases i <;> simp [tail,head]
  · exact ⟨fun h => congrArg _ h,fun h => u x (.inl h)⟩
  · exact ⟨fun h => congrArg _ h.symm,fun h => u x (.inr h.symm)⟩

def extend (u : M.Clean S.root) : Model S.more (D ⊕ Bool) where
  t := tail M
  h := head M
  unique := distinct M
  orient := oriented M
  adj := by
    rintro (x|i) (y|j)
    · simpa [nextAdj,head,tail] using M.adj x y
    · exact mixed M u x j
    · rw [S.more.symm,or_comm]; exact mixed M u y i
    · fin_cases i <;> fin_cases j <;> simp [nextAdj,head,tail,(M.diff S.root).symm]

theorem fresh (u : M.Clean S.root) : (extend M u).Clean S.c := by
  rintro (x|i)
  · simp [extend,head,tail,c]
  · fin_cases i <;> simp [extend,head,tail,c]

theorem step_line (u : S.Free) (bend : Bool) : Line (S.step bend).G := by
  obtain ⟨D,_,M,h⟩ := u
  let _ := Fintype.ofFinite D
  exact (extend M h).line

theorem straight (u : S.Free) : (S.step false).Free := by
  obtain ⟨D,_,M,h⟩ := u
  let _ := Fintype.ofFinite D
  exact ⟨D ⊕ Bool,inferInstance,extend M h,fresh M h⟩

end Squares.Mark
