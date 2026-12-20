import Basis

namespace Singleton

variable {a b c p q : Ink} {u v : Row} {w : Col}

theorem mass_bounds (a : Ink) : mass a ≤ 1 := by unfold mass; split <;> decide

theorem mass_pos (a : Ink) : mass a=1 ↔ a ≠ 0 := by simp [mass]

theorem covered_pos (h : covered p a b c) :
    1 ≤ mass p+mass a ∧ 1 ≤ mass p+mass b ∧ 1 ≤ mass p+mass c := by
  revert h p a b c
  decide +kernel

theorem covered_symm (h : covered p a b c) : covered p b a c := by
  unfold covered at *
  grind

theorem covered_triple (h : covered 0 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  revert h a b c
  decide +kernel

theorem unique (h : covered 0 a b c) (t : covered 0 a q c) : b=q := by
  revert h t a b c q
  decide +kernel

theorem cost_bound (h : inside w) : 6 ≤ cost w := by
  have z (i : Fin 6) := (covered_pos (h i)).2.2
  have := z 0
  have := z 1
  have := z 2
  have := z 3
  have := z 4
  have := z 5
  unfold cost total
  omega

theorem inside_bound (h : inside w) : 3 ≤ total w.y := by
  have z (i : Fin 6) := (covered_pos (h i)).2.1
  have A := z 0
  have B := z 2
  have C := z 4
  norm_num [rot] at A B C
  unfold total
  omega

theorem outer_bound (h : outside u w v) :
    6 ≤ total w.x+total u ∧ 6 ≤ total w.x+total v := by
  have z (i : Fin 6) := covered_pos (h i)
  have := z 0
  have := z 1
  have := z 2
  have := z 3
  have := z 4
  have := z 5
  unfold total
  omega

theorem face (h : inside w) (s : cost w=6) (j : Fin 6) :
    mass (w.x j)+mass (w.y j)=1 := by
  have z (i : Fin 6) := (covered_pos (h i)).2.2
  have := z 0
  have := z 1
  have := z 2
  have := z 3
  have := z 4
  have := z 5
  unfold cost total at s
  fin_cases j <;> norm_num <;> omega

theorem outer_zero (a : total u < 6) : ∃ j, u j=0 := by
  by_contra! n
  have b (j) := (mass_pos _).mpr (n j)
  simp [total,b] at a

theorem differing (h : outside u w v) (a : total w.x < 6) : u ≠ v := by
  obtain ⟨i,e⟩ := outer_zero a
  have s := h i
  rw [e] at s
  exact fun t => (covered_triple s).1 (congrFun t i)

def fits (u v : Row) := ∀ j, u j ≠ 0 → v j = u j

theorem fits_size (h : fits u v) : total u ≤ total v ∧ (total u=total v → u=v) := by
  have z (j : Fin 6) : mass (u j) ≤ mass (v j) ∧ (mass (u j)=mass (v j) → u j=v j) := by
    by_cases a : u j=0
    · simp [mass,a,eq_comm]
    simp [h j a]
  have A0 := z 0
  have A1 := z 1
  have A2 := z 2
  have A3 := z 3
  have A4 := z 4
  have A5 := z 5
  unfold total
  refine ⟨by omega,?_⟩
  intro eq
  funext j
  fin_cases j
  · exact A0.2 (by omega)
  · exact A1.2 (by omega)
  · exact A2.2 (by omega)
  · exact A3.2 (by omega)
  · exact A4.2 (by omega)
  · exact A5.2 (by omega)

end Singleton
