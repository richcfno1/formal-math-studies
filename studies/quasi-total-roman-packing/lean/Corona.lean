import Inequality

namespace Roman
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {H : SimpleGraph V}

abbrev pt (v : V) := (v,false)
abbrev leaf (v : V) := (v,true)

def corona (H : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := (x.2=false ∧ y.2=false ∧ H.Adj x.1 y.1) ∨ (x.1=y.1 ∧ x.2 ≠ y.2)
  symm := by
    constructor
    intro _ _ h
    rcases h with ⟨a,b,c⟩|⟨a,b⟩
    · exact Or.inl ⟨b,a,c.symm⟩
    exact Or.inr ⟨a.symm,b.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with ⟨_,_,a⟩|⟨_,a⟩
    · exact a.ne rfl
    exact a rfl

theorem incident (H : SimpleGraph V) (v : V) : (corona H).Adj (pt v) (leaf v) :=
  Or.inr ⟨rfl,by simp⟩

theorem lifted {v w : V} (a : H.Adj v w) : (corona H).Adj (pt v) (pt w) :=
  Or.inl ⟨rfl,rfl,a⟩

theorem sole {v : V} {w : V × Bool} (h : (corona H).Adj (leaf v) w) : w=pt v := by
  obtain ⟨w,b⟩ := w
  cases b <;> simp [corona,leaf,pt] at h ⊢
  exact h.symm

theorem branches {v : V} {w : V × Bool} (h : (corona H).Adj (pt v) w) :
    w=leaf v ∨ ∃ u, H.Adj v u ∧ w=pt u := by
  obtain ⟨w,b⟩ := w
  cases b <;> simp [corona,leaf,pt] at h ⊢
  · exact h
  exact h.symm

theorem safe (H : SimpleGraph V) : NoIso (corona H) := by
  rintro ⟨x,_|_⟩
  · exact ⟨_,incident H x⟩
  exact ⟨_,(incident H x).symm⟩

theorem connected (h : H.Connected) : (corona H).Connected := by
  let := h.nonempty
  let m : H →g (corona H) := ⟨pt,fun a => lifted a⟩
  have r (x : V × Bool) : (corona H).Reachable x (pt x.1) := by
    rcases x with ⟨x,_|_⟩
    · exact .refl _
    exact (incident H x).symm.reachable
  exact ⟨fun x y => (r x).trans (((h.preconnected x.1 y.1).map m).trans (r y).symm)⟩

variable [Fintype V]

omit [Fintype V] in
theorem packingLimit {G : SimpleGraph V} {A D : Finset V} (a : Pack G A) (d : Dom G D) :
    #A ≤ #D := by
  have g (x : V) : ∃ y ∈ D, x=y ∨ G.Adj x y := by
    rcases d x with h|⟨y,m,n⟩
    · exact ⟨x,h,Or.inl rfl⟩
    exact ⟨y,m,Or.inr n⟩
  choose f p q using g
  apply card_le_card_of_injOn f (fun x _ => p x)
  intro x hx y hy e
  by_contra z
  exact a _ hx _ hy z ⟨f y,e ▸ q x,q y⟩

theorem standardOrder (h : NoIso H) : rho H ≤ gamma H ∧ gamma H ≤ total H := by
  obtain ⟨A,a,x⟩ := getDom H
  obtain ⟨B,b,y⟩ := getTot h
  have d : Dom H B := fun v => Or.inr (b v)
  constructor
  · apply peakLe
    intro S t
    exact (packingLimit t a).trans_eq x
  exact (min_le (w:=card) d).trans_eq y

theorem pendantPack (h : NoIso H) : rho (corona H)=Fintype.card V ∧
    gamma (corona H)=Fintype.card V ∧ total (corona H)=Fintype.card V := by
  let L := univ.image (leaf (V:=V))
  let D := univ.image (pt (V:=V))
  have t : Tot (corona H) D := by
    rintro ⟨v,_|_⟩
    · obtain ⟨u,z⟩ := h v
      exact ⟨pt u,mem_image_of_mem _ (mem_univ _),lifted z⟩
    exact ⟨pt v,mem_image_of_mem _ (mem_univ _),(incident H v).symm⟩
  have p : Pack (corona H) L := by
    intro x a y b n z
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨v,g,q⟩ := z
    have left : i=v.1 := g.elim (fun e => congrArg Prod.fst e)
      (fun e => congrArg Prod.fst (sole e).symm)
    have right : j=v.1 := q.elim (fun e => congrArg Prod.fst e)
      (fun e => congrArg Prod.fst (sole e).symm)
    exact n (congrArg leaf (left.trans right.symm))
  have a : #L=Fintype.card V := by
    dsimp [L]
    rw [card_image_of_injective _ (fun x y e => congrArg Prod.fst e),card_univ]
  have b : #D ≤ Fintype.card V := card_image_le.trans_eq card_univ
  have c : #L ≤ rho (corona H) := inPeak p
  have d : total (corona H) ≤ #D := min_le t
  have := standardOrder (safe H)
  omega

end
end Roman
