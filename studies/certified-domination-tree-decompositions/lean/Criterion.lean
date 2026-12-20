import Prune

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

variable {D : Finset V}

theorem unique_two {x y z w : V} (h : G.IsAcyclic) (n : x ≠ z)
    (a : G.Adj x y) (b : G.Adj z y) (c : G.Adj x w) (d : G.Adj z w) : y = w := by
  let p : G.Path x z := ⟨.cons a (.cons b.symm .nil), by
    simp [Walk.isPath_def,a.ne,n,b.symm.ne]⟩
  let q : G.Path x z := ⟨.cons c (.cons d.symm .nil), by
    simp [Walk.isPath_def,c.ne,n,d.symm.ne]⟩
  have eq := congrArg (fun r : G.Path x z => r.val.support)
    ((h.subsingleton_path x z).allEq p q)
  simpa [p,q] using eq

theorem local_swap (h : G.IsAcyclic) (cross : crosses G D) {w x z y : V}
    (hx : x ∈ D) (n : x ≠ z) (a : G.Adj y x) (b : G.Adj y z)
    (u : ¬ hasTip G x) (ne : w ≠ y) (e : G.Adj w x) :
    ∃ t ∈ D, t ≠ x ∧ t ≠ z ∧ G.Adj w t := by
  have nw := (cross e.symm).mp hx
  obtain ⟨t,f,nt⟩ : ∃ t, G.Adj w t ∧ t ≠ x := by
    by_contra! no
    exact u ⟨w,e,no⟩
  refine ⟨t,(cross f.symm).mpr nw,nt,?_,f⟩
  intro eq
  subst t
  exact ne (unique_two h n e.symm f.symm a.symm b.symm)

theorem no_fork (h : G.IsAcyclic) (pair : pairing G D) (cross : crosses G D)
    (opt : #D = gamma G) (y : V) (hy : y ∉ D) (x z : V)
    (a : G.Adj y x) (b : G.Adj y z) (u : ¬ hasTip G x) (v : ¬ hasTip G z) : x = z := by
  by_contra n
  have hx := (cross a.symm).mpr hy
  have hz := (cross b.symm).mpr hy
  let S := insert y ((D.erase x).erase z)
  have keep {w : V} (hw : w ∈ D) (wx : w ≠ x) (wz : w ≠ z) : w ∈ S :=
    mem_insert_of_mem (mem_erase.mpr ⟨wz, mem_erase.mpr ⟨wx,hw⟩⟩)
  have my : y ∈ S := mem_insert_self _ _
  have ds : dominates G S := by
    intro w nw
    have ne : w ≠ y := fun t => nw (t.symm ▸ my)
    by_cases wx : w = x
    · exact ⟨y,my,wx.symm ▸ a.symm⟩
    by_cases wz : w = z
    · exact ⟨y,my,wz.symm ▸ b.symm⟩
    obtain ⟨q,qm,e⟩ := pair.1 _ (fun hw => nw (keep hw wx wz))
    by_cases qx : q = x
    · subst q
      obtain ⟨t,tm,tx,tz,f⟩ := local_swap h cross hx n a b u ne e
      exact ⟨t,keep tm tx tz,f⟩
    by_cases qz : q = z
    · subst q
      obtain ⟨t,tm,tz,tx,f⟩ := local_swap h cross hz (Ne.symm n) b a v ne e
      exact ⟨t,keep tm tx tz,f⟩
    exact ⟨q,keep qm qx qz,e⟩
  have size := (dom_le ds).trans (card_insert_le _ _)
  have lm := card_lt_card (erase_ssubset hx)
  have rm := card_lt_card (erase_ssubset (show z ∈ D.erase x from mem_erase.mpr ⟨(Ne.symm n),hz⟩))
  omega

theorem domination_mono (sub : H ≤ G) : gamma G ≤ gamma H := by
  obtain ⟨D,h,hd⟩ := dom_opt H
  rw [← hd]
  apply dom_le
  intro v n
  obtain ⟨w,m,a⟩ := h v n
  exact ⟨w,m,sub a⟩

theorem preserving_criterion [Nontrivial V] (h : G.IsTree) :
    gamma G = gammaCer G ↔ ∃ H D, H ≤ G ∧ template H D ∧ gamma H = gamma G := by
  constructor
  · intro eq
    obtain ⟨D,p,hd⟩ := optimum_pair h eq
    obtain ⟨H,sub,d,c,t⟩ := minimal_pair p
    have opt : #D = gamma H := le_antisymm (hd.trans_le (domination_mono sub)) (dom_le d.1)
    exact ⟨H,D,sub,⟨d,c,fun _ hx _ a nl => slim d c t hx a nl,
      no_fork (h.isAcyclic.anti sub) d c opt⟩,opt.symm.trans hd⟩
  rintro ⟨H,D,sub,b,eq⟩
  have p : pairing G D := by
    constructor
    · intro x hx
      obtain ⟨y,hy,a⟩ := b.1.1 x hx
      exact ⟨y,hy,sub a⟩
    intro x hx
    obtain ⟨u,v,n,e,f,nu,nv⟩ := b.1.2 _ hx
    exact ⟨u,v,n,sub e,sub f,nu,nv⟩
  exact le_antisymm (gamma_le G)
    ((cert_le (pairing_cert p)).trans (template_opt b).symm.le |>.trans eq.le)

theorem necessary [Nontrivial V] (h : G.IsTree) (eq : gamma G = gammaCer G) :
    ∃ H, decomposition G H ∧ good H ∧ gamma H = gamma G := by
  obtain ⟨H,_,sub,b,eq'⟩ := (preserving_criterion h).mp eq
  exact ⟨H,⟨sub,h.isAcyclic.anti sub,template_min b⟩,template_shape b,eq'⟩

end Certified
