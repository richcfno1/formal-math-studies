import Basis

namespace Rainbow

variable {a b : Ink} {u v : Row} {c : Col}

theorem massLe (h : includes a b) : mass a ≤ mass b ∧ (mass a=mass b → a=b) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,r⟩ := b
  cases i <;> cases j <;> cases k <;> cases r <;> simp_all [includes,mass]

theorem missLe (p a b : Ink) : 2 ≤ mass (miss p a b)+2*mass p+mass a+mass b := by
  by_cases h : p=E
  · subst p
    obtain ⟨i,j⟩ := a
    obtain ⟨k,r⟩ := b
    cases i <;> cases j <;> cases k <;> cases r <;> decide
  have w : 1 ≤ mass p := by
    obtain ⟨i,j⟩ := p
    cases i <;> cases j <;> simp_all [mass,E]
  omega

theorem unionLe (a b : Ink) : mass (join a b) ≤ mass a+mass b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,r⟩ := b
  cases i <;> cases j <;> cases k <;> cases r <;> decide

theorem rowLe (h : subset u v) : total u ≤ total v ∧ (total u=total v → u=v) := by
  have a := massLe (h 0)
  have b := massLe (h 1)
  have c := massLe (h 2)
  have d := massLe (h 3)
  have e := massLe (h 4)
  unfold total
  refine ⟨by omega,?_⟩
  intro eq
  funext j
  fin_cases j
  · exact a.2 (by omega)
  · exact b.2 (by omega)
  · exact c.2 (by omega)
  · exact d.2 (by omega)
  · exact e.2 (by omega)

theorem upperCup (u v : Row) : total (cup u v) ≤ total u+total v := by
  have h (j : Fin 5) : mass (cup u v j) ≤ mass (u j)+mass (v j) := unionLe _ _
  unfold total
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  omega

theorem reqBound (u : Row) : 10 ≤ total (request u)+4*total u := by
  have h (j : Fin 5) :
      2 ≤ mass (request u j)+2*mass (u j)+mass (rev u j)+mass (rot u j) := missLe _ _ _
  unfold total
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  simp only [rev,rot] at a b c d e
  norm_num at a b c d e
  omega

theorem insideBound (h : inside c) : 10 ≤ total c.x+4*total c.y := by
  have := (rowLe h).1
  have := reqBound c.y
  omega

theorem demandBound (c : Col) : 10 ≤ total (demand c)+2*total c.x+total c.y := by
  have h (j : Fin 5) : 2 ≤ mass (demand c j)+2*mass (c.x j)+mass (c.y j) := by
    simpa [demand,mass] using missLe (c.x j) (c.y j) E
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  unfold total
  omega

theorem outsideBound (h : outside u c v) : 10 ≤ total u+total v+cost c+total c.x := by
  have := demandBound c
  have := (rowLe h).1
  have := upperCup u v
  unfold cost
  omega

theorem relation (h : inside c) : 3 ≤ cost c ∧
    (cost c=3 → total c.x=0) ∧ (cost c ≤ 6 → total c.x+2 ≤ cost c) := by
  have := insideBound h
  unfold cost
  omega

end Rainbow
