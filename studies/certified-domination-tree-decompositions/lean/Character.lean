import Local

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

variable {x y a b c d : V}

theorem propagate (P : V → Prop) (base : P c)
    (step : ∀ x, P x → localRule G x ∧ ∀ y, G.Adj x y → P y)
    (e : G.Reachable x c) : localRule G x := by
  have walk {z w : V} (p : G.Walk z w) (hz : P z) : P w := by
    induction p with
    | nil => exact hz
    | cons f _ ih => exact ih ((step _ hz).2 _ f)
  obtain ⟨p⟩ := e.symm
  exact (step x (walk p base)).1

theorem star_local (st : star G c) (e : G.Reachable x c) : localRule G x := by
  have leaves {y} (a : G.Adj c y) : ¬ selected G y ∧ localRule G y := by
    obtain ⟨u,v,n,l,r⟩ := st.1
    exact leaf_local (st.2 _ a) (fun b => n ((b.2 _ l).trans (b.2 _ r).symm))
  apply propagate (fun z => z = c ∨ G.Adj c z) (Or.inl rfl) _ e
  rintro z (rfl|a)
  · obtain ⟨u,v,n,l,r⟩ := st.1
    have sel : selected G z := Or.inl ⟨u,st.2 _ l⟩
    refine ⟨⟨fun _ => ⟨⟨u,v,n,l,r,mt (in_canonical _).mp (leaves l).1,
      mt (in_canonical _).mp (leaves r).1⟩,?_⟩,fun h => (h sel).elim⟩,fun _ h => Or.inr h⟩
    exact fun _ f => ⟨(leaves f).1,fun b => (b (st.2 _ f)).elim⟩
  exact ⟨(leaves a).2,fun w f => Or.inl ((st.2 _ a).2 w f)⟩

def branch (G : SimpleGraph V) (c z : V) : Prop :=
  ∃ y, G.Adj c y ∧ twig G c y ∧ (z = y ∨ leaf G z y)

theorem branch_step {z : V} (br : branch G c z) (nc : ¬ selected G c) :
    localRule G z ∧ ∀ y, G.Adj z y → y = c ∨ branch G c y := by
  obtain ⟨u,a,t,h⟩ := br
  obtain ⟨lu,f⟩ := twig_local t nc
  rcases h with rfl|l
  · refine ⟨lu,fun y g => (f _ g).imp id ?_⟩
    exact fun ⟨b,_⟩ => ⟨_,a,t,Or.inr b⟩
  obtain ⟨b,m,lb⟩ := t
  refine ⟨(leaf_local l (mid_not_leaf m z)).2,fun y g => Or.inr ?_⟩
  exact ⟨u,a,⟨b,m,lb⟩,Or.inl (l.2 _ g)⟩

theorem single_local (h : oneCentre G c) (e : G.Reachable x c) : localRule G x := by
  have tips {y} (a : G.Adj c y) : hasTip G y := by
    obtain ⟨w,_,l⟩ := h.2 y a
    exact ⟨w,l⟩
  obtain ⟨u,a⟩ := h.1
  have nc : ¬ selected G c := by
    apply no_tip _ ⟨u,a,tips a⟩
    intro w b
    obtain ⟨_,m,_⟩ := h.2 w b
    exact mid_not_leaf m c
  apply propagate (fun z => z = c ∨ branch G c z) (Or.inl rfl) _ e
  rintro z (rfl|br)
  · exact ⟨⟨fun s => (nc s).elim,fun _ => ⟨⟨u,a⟩,fun _ b => Or.inl (tips b),
      fun _ _ b _ t _ => (t (tips b)).elim⟩⟩,fun _ b => Or.inr ⟨_,b,h.2 _ b,Or.inl rfl⟩⟩
  exact branch_step br nc

theorem double_local (h : twoCentres G c) (e : G.Reachable x c) : localRule G x := by
  obtain ⟨q,d,m,hc,hd⟩ := h
  have nc := end_local hc m
  have nd := end_local hd
    (show middle G q d c from ⟨m.1.symm,m.2.2.1,m.2.1,fun _ f => (m.2.2.2 _ f).symm⟩)
  have sq : selected G q := by
    right
    intro y a tip
    rcases m.2.2.2 y a with rfl|rfl
    · exact nc (Or.inl tip)
    · exact nd (Or.inl tip)
  apply propagate (fun z => z = q ∨ (z = c ∨ branch G c z) ∨ (z = d ∨ branch G d z))
    (Or.inr (Or.inl (Or.inl rfl))) _ e
  rintro z (rfl|(rfl|u)|(rfl|v))
  · exact ⟨mid_local m sq nc nd,fun _ f => Or.inr ((m.2.2.2 _ f).imp Or.inl Or.inl)⟩
  · refine ⟨bundle_local hc nc sq,fun y a => ?_⟩
    by_cases n : y = q
    · exact Or.inl n
    exact Or.inr (Or.inl (Or.inr ⟨y,a,hc.2 _ n a,Or.inl rfl⟩))
  · have p := branch_step u nc
    exact ⟨p.1,fun _ f => Or.inr (Or.inl (p.2 _ f))⟩
  · refine ⟨bundle_local hd nd sq,fun y a => ?_⟩
    by_cases n : y = q
    · exact Or.inl n
    exact Or.inr (Or.inr (Or.inr ⟨y,a,hd.2 _ n a,Or.inl rfl⟩))
  have p := branch_step v nd
  exact ⟨p.1,fun _ f => Or.inr (Or.inr (p.2 _ f))⟩

theorem good_template (h : good G) : template G (canonical G) := by
  apply from_local
  intro x
  obtain ⟨c,e,f|f|f⟩ := h x
  · exact star_local f e
  · exact single_local f e
  · exact double_local f e

theorem corrected [Nontrivial V] (h : G.IsTree) :
    gamma G = gammaCer G ↔ ∃ H, decomposition G H ∧ good H ∧ gamma H = gamma G := by
  refine ⟨necessary h,?_⟩
  rintro ⟨H,dec,b,eq⟩
  exact (preserving_criterion h).mpr ⟨H,_,dec.1,good_template b,eq⟩
end Certified
