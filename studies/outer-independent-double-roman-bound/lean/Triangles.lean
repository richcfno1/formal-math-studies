import Example

namespace Roman.Family

open SimpleGraph
open scoped Classical

variable {k : ℕ} {x y : V k} {i : Id k}

theorem pendant (a : (graph k).Adj x y) (u : x.2.2=true) :
    (graph k).IsBridge s(x,y) := by
  rcases x with ⟨i,b,t⟩
  change t=true at u
  subst t
  rw [leaf a,isBridge_iff_forall_walk_mem_edges]
  intro p
  cases p with
  | cons g q =>
    rw [Walk.edges_cons,List.mem_cons]
    exact Or.inl (by rw [leaf g])

theorem enters (g : (graph k).Adj x y) (d : x.1 ≠ y.1) (u : x.1 ≠ 0) :
    x=root x.1 ∧ y=root 0 := by
  obtain ⟨_,h|⟨l,r,s⟩⟩ := g
  · exact (d h.1).elim
  exact ⟨Prod.ext rfl l,Prod.ext (s.resolve_left u) r⟩

theorem cross (u : i ≠ 0) (p : (graph k).Walk x y) (m : x.1=i) (n : y.1 ≠ i) :
    s(root i,root 0) ∈ p.edges := by
  induction p with
  | nil => exact (n m).elim
  | @cons a b c g q ih =>
    rw [Walk.edges_cons,List.mem_cons]
    by_cases h : b.1=i
    · exact Or.inr (ih h n)
    obtain ⟨p,q'⟩ := enters g (by rw [m]; exact Ne.symm h) (by rw [m]; exact u)
    rw [m] at p
    exact Or.inl (by rw [p,q'])

theorem joined (g : (graph k).Adj x y) (d : x.1 ≠ y.1) (u : x.1 ≠ 0) :
    (graph k).IsBridge s(x,y) := by
  obtain ⟨l,r⟩ := enters g d u
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  have e := cross u p rfl (Ne.symm d)
  have b : s(x,y)=s(root x.1,root 0) := congrArg₂ (fun a b => s(a,b)) l r
  rw [b]
  exact e

noncomputable def triangle (i : Id k) : Finset (Sym2 (V k)) :=
  {s(core i 0,core i 1),s(core i 1,core i 2),s(core i 2,core i 0)}

theorem within (g : (graph k).Adj x y) (h : ¬(graph k).IsBridge s(x,y)) :
    x.1=y.1 ∧ s(x,y) ∈ triangle x.1 := by
  have b : x.1=y.1 := by
    by_contra d
    by_cases m : x.1=0
    · rw [Sym2.eq_swap] at h
      exact h (joined g.symm (Ne.symm d) (by rw [← m]; exact Ne.symm d))
    exact h (joined g d m)
  have l : x.2.2=false := Bool.eq_false_iff.mpr (fun t => h (pendant g t))
  have r : y.2.2=false := by
    rw [Sym2.eq_swap] at h
    exact Bool.eq_false_iff.mpr (fun t => h (pendant g.symm t))
  refine ⟨b,?_⟩
  have u := g.ne
  rcases x with ⟨i,a,s⟩
  rcases y with ⟨j,c,t⟩
  change i=j at b
  change s=false at l
  change t=false at r
  subst j s t
  fin_cases a <;> fin_cases c <;> simp [triangle,core] at u ⊢

theorem along (p : (graph k).Walk x y)
    (a : ∀ e ∈ p.edges, ¬(graph k).IsBridge e) : p.edges.toFinset ⊆ triangle x.1 := by
  induction p with
  | nil => simp
  | @cons v w z b q ih =>
    rw [Walk.edges_cons] at a ⊢
    obtain ⟨m,l⟩ := within b (a _ List.mem_cons_self)
    have t := ih (fun e g => a e (List.mem_cons_of_mem _ g))
    rw [← m] at t
    simpa using Finset.insert_subset l t

theorem form {C : Finset (Sym2 (V k))} (a : C ∈ cycles (graph k)) :
    ∃ i, C=triangle i := by
  obtain ⟨v,p,h,q⟩ := cycleMem.mp a
  have w : C=p.edges.toFinset := by rw [←q]; ext; simp
  rw [w]
  have l : ∀ e ∈ p.edges, ¬(graph k).IsBridge e := by
    intro e m q
    have t : e ∈ (graph k).edgeFinset := route (show graph k ≤ graph k from le_rfl) p (by
      simpa [Walk.mapLe] using m)
    exact (isBridge_iff_forall_cycle_notMem (mem_edgeFinset.mp t)).mp q p h m
  refine ⟨v.1,Finset.eq_of_subset_of_card_le (along p l) ?_⟩
  rw [List.toFinset_card_of_nodup h.edges_nodup,Walk.length_edges]
  apply le_trans _ h.three_le_length
  simp [triangle,core]

end Roman.Family
