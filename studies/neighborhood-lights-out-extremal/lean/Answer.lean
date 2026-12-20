import Gap

namespace Lights

open Family

theorem first16 : First 16 30030 7 := by
  refine ⟨by decide,?_⟩
  intro j h
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem example16 :
    Fintype.card (V 2)=16 ∧ edges (dense 2)=107 ∧ Winnable (dense 2) 30030 ∧
    predicted 16 7=105 ∧ 107 ≤ maximum 16 30030 := by
  have a := order 2
  have b : edges (dense 2)=107 := by
    have := size 2
    change edges (dense 2)+13=120 at this
    omega
  have w : Winnable (dense 2) 30030 := criterion.mpr (by decide)
  exact ⟨a,b,w,by decide,b ▸ lower a w⟩

theorem count_false : ¬ CountClaim := by
  intro h
  obtain ⟨_,_,_,a,b⟩ := example16
  have q := h _ _ _ (by decide) (by decide) (Nat.even_iff.mpr (by decide))
    (Nat.even_iff.mpr (by decide)) first16
  omega

theorem shape_false : ¬ ShapeClaim := by
  intro h
  have e := attained (order 2) (win (t:=2) (by decide))
  obtain ⟨U,i,G,c,w,r⟩ := e
  have t : Extremal G (12+2*2).factorial := ⟨w,by rw [c]; exact r⟩
  have s := nonpendant c (by decide) (by decide) t
  have d : 2 ≤ Fintype.card U := by rw [c]; decide
  have b : Even (Fintype.card U) := by rw [c,Nat.even_iff]
  have p := at_end d b
  rw [c] at p
  have z := h G (12+2*2).factorial ((12+2*2)/2-1) d
    (large_factorial (by decide)) b (even_factorial (by decide)) (by rw [c]; exact p)
  exact s (z.mp t).2

theorem counterexample : ¬Conjecture1 := fun h => count_false h.1

end Lights
