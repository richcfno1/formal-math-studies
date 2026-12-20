import Paths

namespace Roman
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev brush (n : ℕ) := corona (path n)

theorem leafOnly {i j : Fin n} (h : meet (brush n) (leaf i) (leaf j)) : i=j := by
  obtain ⟨v,a,b⟩ := h
  have x : i=v.1 := a.elim (fun e => congrArg Prod.fst e)
    (fun r => congrArg Prod.fst (sole r).symm)
  have y : j=v.1 := b.elim (fun e => congrArg Prod.fst e)
    (fun r => congrArg Prod.fst (sole r).symm)
  exact x.trans y.symm

theorem projection {x y : Fin n × Bool} (a : (brush n).Adj x y) :
    x.1.val ≤ y.1.val+1 := by
  simp only [brush,corona,path] at a
  omega

theorem distance {x y : Fin n × Bool} (a : meet (brush n) x y) :
    x.1.val ≤ y.1.val+2 := by
  obtain ⟨z,b,c⟩ := a
  have r : x.1.val ≤ z.1.val+1 := b.elim (fun e => by rw [e]; omega) projection
  have s : z.1.val ≤ y.1.val+1 := c.elim (fun e => by rw [e]; omega) (fun h => projection h.symm)
  omega

theorem printCap (n : ℕ) : printedRho (brush n) ≤ 4 := by
  apply peakLe
  intro S h
  let A := S.filter fun x => x.2=true
  let B := S.filter fun x => ¬x.2=true
  have e : #A + #B = #S := card_filter_add_card_filter_not _
  have l : #A ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨i,b⟩ p ⟨j,c⟩ q
    obtain ⟨u,rfl⟩ := mem_filter.mp p
    obtain ⟨v,rfl⟩ := mem_filter.mp q
    by_contra d
    have t := leafOnly (h _ u _ v d)
    exact d (congrArg leaf t)
  have r : #B ≤ 3 := by
    rcases B.eq_empty_or_nonempty with a|a
    · simp [a]
    obtain ⟨u,w,t⟩ := exists_min_image B (fun x => x.1.val) a
    have sub : B ⊆ S := filter_subset _ _
    have c : #B ≤ #(range 3) := by
      apply card_le_card_of_injOn (fun x : Fin n × Bool => x.1.val-u.1.val)
      · intro x z
        apply mem_range.mpr
        dsimp only
        by_cases m : x=u
        · rw [m]; simp
        have := distance (h x (sub z) u (sub w) m)
        omega
      intro x p y q m
      have u1 := t x p
      have u2 := t y q
      have b := (mem_filter.mp p).2
      have d := (mem_filter.mp q).2
      dsimp only at m u1 u2
      exact Prod.ext (by omega) (by grind)
    simpa using c
  omega

theorem printExact (h : 3 ≤ n) : printedRho (brush n)=4 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let S : Finset (Fin n × Bool) := {pt i,pt j,pt k,leaf j}
  have a (x : Fin n × Bool) (m : x ∈ S) : x=pt j ∨ (brush n).Adj x (pt j) := by
    simp only [S,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact Or.inr (lifted (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (lifted (Or.inr rfl))
    exact Or.inr (incident _ _).symm
  have p : Printed (brush n) S := fun x m y b _ => ⟨pt j,a x m,a y b⟩
  have b : #S=4 := by
    have d : i ≠ j := by intro q; have t := congrArg Fin.val q; norm_num [i,j] at t
    have e : i ≠ k := by intro q; have t := congrArg Fin.val q; norm_num [i,k] at t
    have f : j ≠ k := by intro q; have t := congrArg Fin.val q; norm_num [j,k] at t
    simp [S,pt,leaf,d,e,f]
  exact le_antisymm (printCap n) (b.symm.le.trans (inPeak p))

end
end Roman
