import Graph

namespace Nullity.Family

open SimpleGraph
open scoped Classical

variable {q : ℕ} {S : Finset (V q)}

theorem localDom (p : Dominates (graph q) S) (i : Fin q) (a u : Bool) :
    ∃ x ∈ S, x.1=i ∧ (outerV i a u=x ∨ (graph q).Adj (outerV i a u) x) := by
  rcases p (outerV i a u) with t|⟨x,m,l⟩
  · exact ⟨_,t,rfl,Or.inl rfl⟩
  refine ⟨x,m,?_,Or.inr l⟩
  rcases x with ⟨j,b,_|v⟩ <;> exact l.1.symm

theorem miss (x : V q) : ∃ a u, outerV x.1 a u ≠ x ∧
    ¬(graph q).Adj (outerV x.1 a u) x := by
  rcases x with ⟨i,a,_|v⟩
  · exact ⟨!a,true,by simp [outerV,graph]⟩
  exact ⟨a,!v,by simp [outerV,graph]⟩

theorem two (p : Dominates (graph q) S) (i : Fin q) : 2 ≤ (S.filter (·.1=i)).card := by
  obtain ⟨x,e,v,_⟩ := localDom p i false false
  obtain ⟨a,u,n,h⟩ := miss x
  obtain ⟨y,g,w,t⟩ := localDom p x.1 a u
  refine Finset.one_lt_card.mpr ⟨x,Finset.mem_filter.mpr ⟨e,v⟩,
    y,Finset.mem_filter.mpr ⟨g,w.trans v⟩,?_⟩
  rintro rfl
  exact t.elim n h

theorem domination (q : ℕ) : gamma (graph q)=2*q := by
  obtain ⟨S,p,m⟩ := best (graph q)
  have l := domBound (easyDom q)
  rw [size] at l
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => two p i)
  rw [Finset.sum_card_fiberwise_eq_card_filter S Finset.univ Prod.fst] at h
  simp [m] at h
  omega

end Nullity.Family
