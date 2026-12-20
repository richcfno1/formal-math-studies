import Parameters

namespace Roman
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {P : Finset V}

def CloseCover (G : SimpleGraph V) (S A : Finset V) :=
  ∀ x ∈ S, x ∈ A ∨ ∃ y ∈ A, G.Adj x y

def OpenCover (G : SimpleGraph V) (S B : Finset V) :=
  ∀ x ∈ S, ∃ y ∈ B, G.Adj x y

theorem flip {x y : V} (h : meet G x y) : meet G y x := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,b,a⟩

theorem extend {x : V} (h : Pack G P) (e : ∀ y ∈ P, ¬meet G x y) :
    Pack G (insert x P) := by
  intro y a z b n m
  rcases mem_insert.mp a with rfl|t
  · have v := mem_insert.mp b
    exact e z (v.resolve_left n.symm) m
  rcases mem_insert.mp b with rfl|u
  · exact e y t (flip m)
  exact h y t z u n m

theorem openInsert {S A : Finset V} {x y : V}
    (h : OpenCover G (S.erase x) A) (a : G.Adj x y) :
    OpenCover G S (insert y A) := by
  intro j m
  by_cases e : j=x
  · exact ⟨y,mem_insert_self _ _,e.symm ▸ a⟩
  obtain ⟨k,p,q⟩ := h j (mem_erase.mpr ⟨e,m⟩)
  exact ⟨k,mem_insert_of_mem p,q⟩

theorem closedInsert {S A : Finset V} {x y : V}
    (h : CloseCover G (S.erase x) A) (a : x=y ∨ G.Adj x y) :
    CloseCover G S (insert y A) := by
  intro j m
  by_cases e : j=x
  · subst j
    rcases a with rfl|r
    · exact Or.inl (mem_insert_self _ _)
    exact Or.inr ⟨y,mem_insert_self _ _,r⟩
  rcases h j (mem_erase.mpr ⟨e,m⟩) with p|⟨k,p,q⟩
  · exact Or.inl (mem_insert_of_mem p)
  exact Or.inr ⟨k,mem_insert_of_mem p,q⟩

theorem covers (h : NoIso G) (S : Finset V) :
    ∃ A B P : Finset V, P ⊆ S ∧ Pack G P ∧ CloseCover G S A ∧ OpenCover G S B ∧
    #A+#B ≤ #S+#P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · refine ⟨∅,∅,∅,?_⟩
      simp [Pack,CloseCover,OpenCover]
    have recPair (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (hne : x ≠ y) :
        ∃ A B P : Finset V, P ⊆ (S.erase x).erase y ∧ Pack G P ∧
          CloseCover G ((S.erase x).erase y) A ∧ OpenCover G ((S.erase x).erase y) B ∧
          #A+#B+2 ≤ #S+#P := by
      have u := mem_erase.mpr ⟨hne.symm,hy⟩
      obtain ⟨A,B,P,p,t,a,b,q⟩ := ih ((S.erase x).erase y)
        (ssubset_trans (erase_ssubset u) (erase_ssubset hx))
      have := card_erase_add_one hx
      have := card_erase_add_one u
      exact ⟨A,B,P,p,t,a,b,by omega⟩
    by_cases c : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
    · obtain ⟨u,hu,y,hy,n,z,g,r⟩ := c
      obtain ⟨A,B,P,p,t,a,b,q⟩ := recPair u hu y hy n
      have sub := (p.trans (erase_subset _ _)).trans (erase_subset _ _)
      have i := openInsert (openInsert b r) g
      have j := closedInsert (closedInsert a (Or.inr r)) (Or.inr g)
      rw [insert_idem] at i j
      exact ⟨_,_,P,sub,t,j,i,by have := card_insert_le z A; have := card_insert_le z B; omega⟩
    by_cases e : ∃ y ∈ S, G.Adj x y
    · obtain ⟨y,hy,g⟩ := e
      obtain ⟨A,B,P,p,t,a,b,q⟩ := recPair x hx y hy g.ne
      have sub := p.trans (erase_subset _ _)
      have dis : ∀ u ∈ P, ¬meet G x u := by
        intro u hu m
        have hx' := mem_erase.mp (sub hu)
        have hy' := mem_erase.mp (p hu)
        obtain ⟨z,r,s⟩ := m
        have w : G.Adj x u ∨ ∃ z, G.Adj x z ∧ G.Adj u z := by
          rcases r with rfl|r <;> rcases s with rfl|s
          · exact (hx'.1 rfl).elim
          · exact Or.inl s.symm
          · exact Or.inl r
          exact Or.inr ⟨_,r,s⟩
        rcases w with r|r
        · exact c ⟨u,hx'.2,y,hy,hy'.1,x,r.symm,g.symm⟩
        exact c ⟨x,hx,u,hx'.2,hx'.1.symm,r⟩
      have i := openInsert (openInsert b g.symm) g
      have j := closedInsert (closedInsert a (Or.inr g.symm)) (Or.inl rfl)
      rw [insert_idem] at j
      have sz := card_insert_of_notMem (show x ∉ P from fun m => notMem_erase _ _ (sub m))
      refine ⟨_,_,insert x P,insert_subset hx (sub.trans (erase_subset _ _)),extend t dis,j,i,?_⟩
      have := card_insert_le x A
      have := card_insert_le x B
      have := card_insert_le y (insert x B)
      omega
    obtain ⟨A,B,P,p,t,a,b,q⟩ := ih _ (erase_ssubset hx)
    obtain ⟨y,r⟩ := h x
    have dis : ∀ u ∈ P, ¬meet G x u := by
      intro u hu m
      obtain ⟨n,v⟩ := mem_erase.mp (p hu)
      obtain ⟨z,g,l⟩ := m
      rcases g with rfl|g <;> rcases l with rfl|l
      · contradiction
      · exact e ⟨u,v,l.symm⟩
      · exact e ⟨u,v,g⟩
      exact c ⟨x,hx,u,v,n.symm,z,g,l⟩
    have sz := card_insert_of_notMem (show x ∉ P from fun m => notMem_erase _ _ (p m))
    refine ⟨_,_,insert x P,insert_subset hx (p.trans (erase_subset _ _)),extend t dis,
      closedInsert a (Or.inl rfl),openInsert b r,?_⟩
    have := card_insert_le x A
    have := card_insert_le y B
    have := card_erase_add_one hx
    omega

end Roman
