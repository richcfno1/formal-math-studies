import Covers

namespace Roman

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → Fin 3}

def twos (f : V → Fin 3) := univ.filter fun x => f x=2
def helpers (G : SimpleGraph V) (f : V → Fin 3) :=
  univ.filter fun x => f x=1 ∧ ∃ y, G.Adj x y ∧ f y=2
def rest (G : SimpleGraph V) (f : V → Fin 3) :=
  univ.filter fun x => f x=1 ∧ ¬∃ y, G.Adj x y ∧ f y=2

theorem counting (S : Finset V) : (∑ x, if x ∈ S then (1:ℕ) else 0)=#S := by
  rw [sum_ite_mem]
  simp

theorem decomposition (G : SimpleGraph V) (f : V → Fin 3) :
    weight f = #(twos f)+#(twos f)+#(helpers G f)+#(rest G f) := by
  rw [weight,←counting,←counting,←counting,←sum_add_distrib,
       ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have aux (n : Fin 3) (P : Prop) [Decidable P] : n.val=
      (if n=2 then 1 else 0)+(if n=2 then 1 else 0)+
      (if n=1 ∧ P then 1 else 0)+(if n=1 ∧ ¬P then 1 else 0) := by
    by_cases t : P <;> fin_cases n <;> simp [t]
  simp only [twos,helpers,rest,mem_filter,mem_univ,true_and]
  exact aux (f x) (∃ y, G.Adj x y ∧ f y=2)

theorem outDom {A : Finset V} (h : QTR G f) (s : CloseCover G (rest G f) A) :
    Dom G (twos f ∪ A) := by
  intro x
  by_cases a : f x=2
  · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩))
  by_cases b : ∃ y, G.Adj x y ∧ f y=2
  · obtain ⟨y,g,r⟩ := b
    exact Or.inr ⟨y,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,r⟩),g⟩
  have w : f x ≠ 0 := fun e => b (h.1 x e)
  rcases s x (mem_filter.mpr ⟨mem_univ _,by omega,b⟩) with r|⟨y,r,t⟩
  · exact Or.inl (mem_union_right _ r)
  exact Or.inr ⟨y,mem_union_right _ r,t⟩

theorem outTot {B : Finset V} (h : QTR G f) (s : OpenCover G (rest G f) B) :
    Tot G (twos f ∪ helpers G f ∪ B) := by
  intro x
  by_cases a : f x=2
  · obtain ⟨y,g,p⟩ := h.2 x a
    refine ⟨y,mem_union_left _ (mem_union.mpr ?_),g⟩
    by_cases r : f y=2
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,r⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,by omega,x,g.symm,a⟩)
  by_cases b : ∃ y, G.Adj x y ∧ f y=2
  · obtain ⟨y,g,r⟩ := b
    exact ⟨y,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,r⟩)),g⟩
  have w : f x ≠ 0 := fun e => b (h.1 x e)
  obtain ⟨y,r,t⟩ := s x (mem_filter.mpr ⟨mem_univ _,by omega,b⟩)
  exact ⟨y,mem_union_right _ r,t⟩

theorem localBound (n : NoIso G) (h : QTR G f) :
    ∃ P ⊆ rest G f, Pack G P ∧ gamma G+total G ≤ weight f + #P := by
  obtain ⟨A,B,P,p,t,a,b,q⟩ := covers n (rest G f)
  have u : gamma G ≤ #(twos f ∪ A) := min_le (outDom h a)
  have v : total G ≤ #(twos f ∪ helpers G f ∪ B) := min_le (outTot h b)
  have := card_union_le (twos f) A
  have := card_union_le (twos f) (helpers G f)
  have := card_union_le (twos f ∪ helpers G f) B
  have := decomposition G f
  exact ⟨P,p,t,by omega⟩

theorem standard (n : NoIso G) : Claim G (rho G) := by
  obtain ⟨f,h,e⟩ := getQTR G
  obtain ⟨P,_,p,t⟩ := localBound n h
  have s : #P ≤ rho G := inPeak p
  unfold Claim
  omega

theorem equality (n : NoIso G) (h : QTR G f) (e : weight f=quasi G)
    (t : gamma G+total G=quasi G+rho G) :
    ∃ P ⊆ rest G f, Pack G P ∧ #P=rho G := by
  obtain ⟨P,a,p,q⟩ := localBound n h
  have s : #P ≤ rho G := inPeak p
  exact ⟨P,a,p,by omega⟩

end
end Roman
