import Orthogonal

namespace Nullity

open SimpleGraph
open scoped Classical

variable {V C I : Type} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}

theorem rankBound (P : Pattern G C I) :
    eta G + Fintype.card C + Fintype.card I ≤ Fintype.card V := by
  let u : C ⊕ I → V := Sum.elim P.c P.x
  have t : LinearIndependent ℝ (fun i => (matrix G).col (u i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f q
    have r : P.relation (fun i => f (.inl i)) (fun i => f (.inr i)) := by
      intro v
      have l := congrFun q v
      rw [Fintype.sum_sum_type] at l
      simpa [Finset.sum_apply,u,Matrix.col] using l
    rintro (i|j)
    · exact Pattern.first r i
    exact Pattern.second r j
  have h := columns u t
  rw [Fintype.card_sum] at h
  have := rankNull G
  omega

omit [Fintype V] in
def Hits (G : SimpleGraph V) (S A : Finset V) :=
  ∀ v ∈ A, ∃ x ∈ S, G.Adj v x

omit [Fintype V] in
theorem privateNeighbor {A B : Finset V} (h : Hits G A B) :
    ∃ S ⊆ A, Hits G S B ∧
      ∃ f : S → V, (∀ u, f u ∈ B) ∧ ∀ u v : S, G.Adj (f u) v ↔ u=v := by
  let F := A.powerset.filter (fun S => Hits G S B)
  have a : A ∈ F := by simp [F,h]
  obtain ⟨S,m,z⟩ := Finset.exists_min_image F Finset.card ⟨A,a⟩
  obtain ⟨s,r⟩ := Finset.mem_filter.mp m
  have b := Finset.mem_powerset.mp s
  refine ⟨S,b,r,?_⟩
  have e (u : S) : ∃ y ∈ B, ∀ v : S, G.Adj y v ↔ u=v := by
    have q : ¬ Hits G (S.erase u.val) B := by
      intro l
      have p : S.erase u.val ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans b),l⟩
      exact (Finset.card_erase_lt_of_mem u.property).not_ge (z _ p)
    unfold Hits at q
    push Not at q
    obtain ⟨y,a,t⟩ := q
    obtain ⟨x,d,l⟩ := r y a
    have xu : x=u.val := by
      by_contra g
      exact t x (Finset.mem_erase.mpr ⟨g,d⟩) l
    refine ⟨y,a,fun v => ⟨?_,?_⟩⟩
    · intro f
      by_contra g
      exact t _ (Finset.mem_erase.mpr ⟨fun i => g (Subtype.ext i.symm),v.property⟩) f
    rintro rfl
    exact xu ▸ l
  choose f g t using e
  exact ⟨f,g,t⟩

def Stable (G : SimpleGraph V) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y

omit [Fintype V] in
theorem stableSet (G : SimpleGraph V) (A : Finset V) :
    ∃ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) ∧ Hits G S (A \ S) := by
  let F := A.powerset.filter (Stable G)
  obtain ⟨S,m,z⟩ := Finset.exists_max_image F Finset.card
    ⟨∅,by simp [F,Stable]⟩
  obtain ⟨s,r⟩ := Finset.mem_filter.mp m
  have b := Finset.mem_powerset.mp s
  refine ⟨S,b,r,?_⟩
  intro x h
  obtain ⟨a,c⟩ := Finset.mem_sdiff.mp h
  by_contra! l
  have q : insert x S ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset a b),?_⟩
    intro u fu v gv
    rcases Finset.mem_insert.mp fu with rfl|f <;> rcases Finset.mem_insert.mp gv with rfl|g
    · exact fun h => h.ne rfl
    · exact l _ g
    · exact fun t => l _ f t.symm
    exact r _ f _ g
  have := z _ q
  rw [Finset.card_insert_of_notMem c] at this
  omega

end Nullity
