import Template

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

variable {D : Finset V}

theorem optimum_pair [Nontrivial V] (h : G.IsTree) (eq : gamma G = gammaCer G) :
    ∃ D, pairing G D ∧ #D = gamma G := by
  obtain ⟨D,d,c⟩ := cert_opt G
  rw [← eq] at c
  refine ⟨D,⟨d.1,?_⟩,c⟩
  intro x hx
  rcases d.2 _ hx with all|two
  · have dom : dominates G (D.erase x) := by
      intro y ne
      by_cases yx : y = x
      · subst y
        obtain ⟨z,a⟩ := h.connected.preconnected.exists_adj_of_nontrivial x
        exact ⟨z,mem_erase.mpr ⟨a.ne.symm,all _ a⟩,a⟩
      obtain ⟨z,hz,a⟩ := d.1 _ (fun hy => ne (mem_erase.mpr ⟨yx,hy⟩))
      have zx : z ≠ x := by
        intro e
        subst z
        exact ne (mem_erase.mpr ⟨yx,all _ a.symm⟩)
      exact ⟨z,mem_erase.mpr ⟨zx,hz⟩,a⟩
    have := dom_le dom
    have := card_lt_card (erase_ssubset hx)
    omega
  · exact two

def opposite (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ D ↔ y ∉ D)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by have := h.2; tauto⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cut_pair (d : pairing G D) : pairing (opposite G D) D := by
  constructor
  · intro y hy
    obtain ⟨x,hx,a⟩ := d.1 _ hy
    exact ⟨x,hx,a,iff_of_false hy (not_not.mpr hx)⟩
  intro x hx
  obtain ⟨a,b,n,p,q,ha,hb⟩ := d.2 _ hx
  exact ⟨a,b,n,⟨p,iff_of_true hx ha⟩,⟨q,iff_of_true hx hb⟩,ha,hb⟩

theorem minimal_pair (d : pairing G D) :
    ∃ H ≤ G, pairing H D ∧ crosses H D ∧ (∀ K ≤ H, pairing K D → H ≤ K) := by
  let S := {H | H ≤ opposite G D ∧ pairing H D}
  obtain ⟨H,minH⟩ := (Set.toFinite S).exists_minimal
    (show S.Nonempty from ⟨opposite G D,le_rfl,cut_pair d⟩)
  have h : H ≤ opposite G D ∧ pairing H D := minH.1
  exact ⟨H,fun _ _ a => (h.1 a).1,h.2,fun _ _ a => (h.1 a).2,
    fun _ sub p => minH.le_of_le ⟨sub.trans h.1,p⟩ sub⟩

theorem slim (p : pairing H D) (cross : crosses H D)
    (mi : ∀ K ≤ H, pairing K D → H ≤ K) {x y : V}
    (hx : x ∈ D) (a : H.Adj x y) (nl : ¬ leaf H y x) :
    ∃ z, middle H x y z := by
  have hy := (cross a).mp hx
  obtain ⟨u,v,ne,e,f,_,_⟩ := p.2 _ hx
  obtain ⟨z,nz,b⟩ : ∃ z, z ≠ y ∧ H.Adj x z := by
    by_cases h : u = y
    · exact ⟨v,h ▸ ne.symm,f⟩
    · exact ⟨u,h,e⟩
  refine ⟨z,nz.symm,a,b,?_⟩
  intro w c
  by_contra! bad
  obtain ⟨t,g,nt⟩ : ∃ t, H.Adj y t ∧ t ≠ x := by
    by_contra! no
    exact nl ⟨a.symm,no⟩
  let K := H.deleteEdges {s(x,y)}
  have keep {i j : V} (ad : H.Adj i j) (hi : i ∈ D) (n : i ≠ x ∨ j ≠ y) : K.Adj i j := by
    apply deleteEdges_adj.mpr
    refine ⟨ad,fun eq => ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with r|r
    · exact n.elim (fun h => h r.1) (fun h => h r.2)
    · exact hy (r.1 ▸ hi)
  have kp : pairing K D := by
    constructor
    · intro i ni
      by_cases e' : i = y
      · subst i
        have ht := (cross g.symm).mpr hy
        exact ⟨t,ht,(keep g.symm ht (Or.inl nt)).symm⟩
      obtain ⟨j,hj,d⟩ := p.1 _ ni
      exact ⟨j,hj,(keep d.symm hj (Or.inr e')).symm⟩
    intro i hi
    by_cases ch : i = x
    · subst i
      exact ⟨w,z,bad.2,keep c hx (Or.inr bad.1),keep b hx (Or.inr nz),
        (cross c).mp hx,(cross b).mp hx⟩
    obtain ⟨i',j',n,d,l,di,dj⟩ := p.2 _ hi
    exact ⟨i',j',n,keep d hi (Or.inl ch),keep l hi (Or.inl ch),di,dj⟩
  have cut := mi K (H.deleteEdges_le _) kp a
  exact (deleteEdges_adj.mp cut).2 (Set.mem_singleton _)

end Certified
