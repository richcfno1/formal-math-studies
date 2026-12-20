import Broom

namespace Harmonic
namespace Broom

open SimpleGraph
open scoped Classical

variable {s : ℕ}

theorem number (p : 1 ≤ s) : Minimum (tree s) 4 := by
  refine ⟨⟨{pt 0,pt 1,pt 2,pt 3},?_,by simp [pt]⟩,?_⟩
  · rintro (x|i)
    · exact ⟨pt 0,by simp,(edge x).symm⟩
    fin_cases i
    · exact ⟨pt 1,by simp,Or.inl rfl⟩
    · exact ⟨pt 0,by simp,Or.inr rfl⟩
    · exact ⟨pt 1,by simp,Or.inr rfl⟩
    · exact ⟨pt 2,by simp,Or.inr rfl⟩
    exact ⟨pt 3,by simp,Or.inr rfl⟩
  intro S h
  obtain ⟨x,m,a⟩ := h (.inl ⟨0,p⟩)
  obtain ⟨y,l,b⟩ := h (pt 4)
  obtain ⟨z,o,c⟩ := h (pt 3)
  obtain ⟨w,u,d⟩ := h (pt 0)
  rw [← mem_neighborFinset,leaf,Finset.mem_singleton] at a
  rw [← mem_neighborFinset,n4,Finset.mem_singleton] at b
  rw [← mem_neighborFinset,n3,Finset.mem_insert,Finset.mem_singleton] at c
  rw [← mem_neighborFinset,n0,Finset.mem_insert,Finset.mem_map] at d
  subst x y
  have f : ({pt 0,pt 3,z,w} : Finset (V s)) ⊆ S := by
    intro i r
    simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl <;> assumption
  refine le_trans ?_ (Finset.card_le_card f)
  rcases c with rfl|rfl <;> rcases d with rfl|⟨i,_,rfl⟩ <;> simp [pt]

noncomputable def weight (s : ℕ) (x : V s) : ℚ :=
  ∑ y ∈ (tree s).neighborFinset x, 1 / (((tree s).degree x:ℚ)+(tree s).degree y)

theorem w0 (s : ℕ) : weight s (pt 0)=
    1/((s:ℚ)+1+2)+(s:ℚ)*(1/(s+1+1)) := by
  unfold weight
  rw [n0,Finset.sum_insert (by simp [pt]),Finset.sum_map]
  simp [d0,d1]
  trans ∑ _i : Fin s, ((s:ℚ)+1+1)⁻¹
  · apply Finset.sum_congr rfl
    intro i _
    change ((s:ℚ)+1+((tree s).degree (.inl i):ℚ))⁻¹=_
    rw [leafD,Nat.cast_one]
  simp

theorem value (s : ℕ) :
    index (tree s)=2*(s:ℚ)/(s+2)+2/((s:ℚ)+3)+5/3 := by
  change ∑ x, weight s x=_
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin s, weight s (.inl i))+(∑ i : Fin 5, weight s (pt i))=_
  simp only [Fin.sum_univ_succ,w0]
  simp [weight,leaf,leafD,n1,n2,n3,n4,d0,d1,d2,d3,d4]
  ring

theorem gap (s : ℕ) :
    proposed (Fintype.card (V s)) 4-index (tree s)=1/12-1/(((s:ℚ)+2)*(s+3)) := by
  rw [value]
  simp [V,proposed]
  ring_nf
  field_simp
  ring

theorem counter (p : 2 ≤ s) : (tree s).IsTree ∧ Minimum (tree s) 4 ∧
    index (tree s) < proposed (Fintype.card (V s)) 4 := by
  refine ⟨isTree s,number (by omega),?_⟩
  have a : 2 ≤ (s:ℚ) := by exact_mod_cast p
  have b : 0 < 1/12-1/(((s:ℚ)+2)*(s+3)) := by
    field_simp
    nlinarith
  rw [← gap] at b
  exact sub_pos.mp b

end Broom
end Harmonic
