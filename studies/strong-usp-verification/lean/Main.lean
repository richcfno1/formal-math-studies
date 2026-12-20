import USP.Fixed

/-! Concrete checks of the published definition, using zero-based letters. -/

namespace SUSP

/-- Anderson and Le (arXiv:2307.06463, p. 14) give the two words 12 and 33. -/
theorem source_example : (2, [[0,1],[2,2]]) ∈ Cert.StrongUSP := by
  refine ⟨by simp [Cert.valid], ?_⟩
  change Strong (Cert.puzzle (2, [[0,1],[2,2]]))
  intro f g h
  change Equiv.Perm (Fin 2) at f g h
  let i := f.symm 0
  have hf : f i = 0 := f.apply_symm_apply 0
  have same (p : Equiv.Perm (Fin 2)) (hp : p i = 0) : f = p := by
    ext j
    by_cases hj : j = i
    · rw [hj, hf, hp]
    · have a : f j ≠ 0 := fun h => hj (f.injective (h.trans hf.symm))
      have b : p j ≠ 0 := fun h => hj (p.injective (h.trans hp.symm))
      omega
  have cases2 (j : Fin 2) : j = 0 ∨ j = 1 := by omega
  rcases cases2 (g i) with hg | hg <;> rcases cases2 (h i) with hh | hh
  · exact Or.inl ⟨same g hg, (same g hg).symm.trans (same h hh)⟩
  · right; refine ⟨i, 0, ?_⟩; rw [hf, hg, hh]; unfold exactlyTwo; decide
  · let j := g.symm 0
    have hj : g j = 0 := g.apply_symm_apply 0
    have ne : j ≠ i := by intro e; rw [e, hg] at hj; contradiction
    have a : f j = 1 := (cases2 _).resolve_left (fun e => ne (f.injective (e.trans hf.symm)))
    have b : h j = 1 := (cases2 _).resolve_left (fun e => ne (h.injective (e.trans hh.symm)))
    right; refine ⟨j, 1, ?_⟩; rw [a, hj, b]; unfold exactlyTwo; decide
  · right; refine ⟨i, 0, ?_⟩; rw [hf, hg, hh]; unfold exactlyTwo; decide

/-- A swap in the third copy goes undetected when no row uses the third letter. -/
theorem negative_example : (2, [[0,0],[0,1]]) ∉ Cert.StrongUSP := by
  rw [Cert.StrongUSP_eq, Set.notMem_compl_iff]
  exact Or.inr ⟨[([0,0],[0,0],[0,1]), ([0,1],[0,1],[0,0])], by decide⟩

end SUSP
