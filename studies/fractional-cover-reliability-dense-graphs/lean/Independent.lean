import Model

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

def Triple (G : SimpleGraph V) :=
  ∃ x y z, Gᶜ.Adj x y ∧ Gᶜ.Adj x z ∧ Gᶜ.Adj y z

def Free (G : SimpleGraph V) (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

variable [Fintype V]

def independent (G : SimpleGraph V) := Finset.univ.filter (Free G)
def singles (V : Type) [Fintype V] := Finset.univ.image (fun x : V => ({x} : Finset V))
def pairs (G : SimpleGraph V) := Gᶜ.edgeFinset.image Sym2.toFinset
def small (G : SimpleGraph V) := insert ∅ (singles V ∪ pairs G)

omit [Fintype V] in
theorem freePair (x y : V) (e : x ≠ y) : Free G {x,y} ↔ Gᶜ.Adj x y := by
  rw [compl_adj]
  simp [Free,adj_comm,e]

omit [Fintype V] in
theorem symInj : Function.Injective (@Sym2.toFinset V _) := by
  intro a b h
  exact Sym2.ext (fun x => by rw [← Sym2.mem_toFinset,h,Sym2.mem_toFinset])

theorem inPairs {s : Finset V} : s ∈ pairs G ↔ s.card=2 ∧ Free G s := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,y⟩⟩,u,rfl⟩ := Finset.mem_image.mp h
    have a : Gᶜ.Adj x y := by simpa using u
    rw [Sym2.toFinset_mk_eq,freePair _ _ a.ne]
    exact ⟨by simp [a.ne],a⟩
  rintro ⟨h,f⟩
  obtain ⟨x,y,e,rfl⟩ := Finset.card_eq_two.mp h
  refine Finset.mem_image.mpr ⟨s(x,y),?_,Sym2.toFinset_mk_eq⟩
  simpa using (freePair x y e).mp f

theorem inSingles {s : Finset V} : s ∈ singles V ↔ s.card=1 := by
  simp [singles,Finset.card_eq_one,eq_comm]

theorem smallCount (G : SimpleGraph V) :
    (small G).card = Fintype.card V + Gᶜ.edgeFinset.card + 1 := by
  have p : ∅ ∉ (singles V ∪ pairs G) := by simp [inPairs,inSingles]
  have d : Disjoint (singles V) (pairs G) := by
    rw [Finset.disjoint_left]
    intro s a b
    have := inSingles.mp a
    have := (inPairs.mp b).1
    omega
  rw [small,Finset.card_insert_of_notMem p,Finset.card_union_of_disjoint d,pairs,singles,
    Finset.card_image_of_injective _ symInj,Finset.card_image_of_injective _ (by
      intro x y h
      simpa using h),Finset.card_univ]

theorem inSmall {s : Finset V} : s ∈ small G ↔ s.card ≤ 2 ∧ Free G s := by
  simp only [small,Finset.mem_insert,Finset.mem_union,inSingles,inPairs]
  constructor
  · rintro (rfl|h|⟨h,k⟩)
    · simp [Free]
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
      simp [Free]
    exact ⟨h.le,k⟩
  rintro ⟨h,k⟩
  simp only [← Finset.card_eq_zero,k,and_true]
  omega

omit [Fintype V] in
theorem large {s : Finset V} (f : Free G s) (h : 3 ≤ s.card) : Triple G := by
  obtain ⟨t,l,q⟩ := Finset.exists_subset_card_eq h
  obtain ⟨x,y,z,a,b,c,rfl⟩ := Finset.card_eq_three.mp q
  refine ⟨x,y,z,?_,?_,?_⟩ <;> rw [compl_adj] <;> constructor <;>
    first | assumption | exact f _ (l (by simp)) _ (l (by simp))

theorem countNoTriple (h : ¬ Triple G) :
    (independent G).card = Fintype.card V + Gᶜ.edgeFinset.card + 1 := by
  rw [← smallCount]
  congr 1
  ext s
  simp only [independent,Finset.mem_filter,Finset.mem_univ,true_and,inSmall]
  exact ⟨fun f => ⟨by by_contra! q; exact h (large f q),f⟩,And.right⟩

theorem countTriple (h : Triple G) :
    Fintype.card V + Gᶜ.edgeFinset.card + 1 < (independent G).card := by
  rw [← smallCount]
  obtain ⟨x,y,z,a,b,c⟩ := h
  have f : Free G {x,y,z} := by
    simp only [compl_adj] at a b c
    simp [Free,a.2,b.2,c.2,show ¬ G.Adj y x from mt Adj.symm a.2,
      show ¬ G.Adj z x from mt Adj.symm b.2,show ¬ G.Adj z y from mt Adj.symm c.2]
  apply Finset.card_lt_card
  refine ⟨fun s e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(inSmall.mp e).2⟩,?_⟩
  intro l
  have t := (inSmall.mp (l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩))).1
  simp [a.ne,b.ne,c.ne] at t

end
end FRel
