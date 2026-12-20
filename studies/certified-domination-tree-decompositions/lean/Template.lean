import Branch

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

variable {D E : Finset V}

theorem template_opt (h : template G D) : gamma G = #D := by
  obtain ⟨E,de,ce⟩ := dom_opt G
  apply le_antisymm (dom_le h.1.1)
  rw [← ce]
  have alt (x : V) (hx : x ∈ D) :
      ∃ w ∈ E, w = x ∨ (G.Adj x w ∧ (leaf G w x ∨ ¬ hasTip G x)) := by
    by_cases he : x ∈ E
    · exact ⟨x,he,Or.inl rfl⟩
    by_cases tip : hasTip G x
    · obtain ⟨w,l⟩ := tip
      by_cases hw : w ∈ E
      · exact ⟨w,hw,Or.inr ⟨l.1.symm,Or.inl l⟩⟩
      obtain ⟨z,hz,a⟩ := de _ hw
      exact (he (l.2 _ a ▸ hz)).elim
    obtain ⟨w,hw,a⟩ := de _ he
    exact ⟨w,hw,Or.inr ⟨a,Or.inr tip⟩⟩
  choose! f ef prop using alt
  refine card_le_card_of_injOn f (fun x hx => ef x hx) ?_
  intro x hx y hy eq
  have px := prop x hx
  rw [eq] at px
  rcases px with ex|⟨a,b⟩ <;> rcases prop y hy with ey|⟨c,d⟩
  · exact ex.symm.trans ey
  · exact ((h.2.1 c).mp hy (ex.symm ▸ hx)).elim
  · exact ((h.2.1 a).mp hx (ey.symm ▸ hy)).elim
  rcases b with l|nt
  · exact (l.2 _ c.symm).symm
  rcases d with l|nu
  · exact l.2 _ a.symm
  exact h.2.2.2 _ ((h.2.1 a).mp hx) x y a.symm c.symm nt nu

theorem leaf_lifts (h : H ≤ G) (p : pairing H E) {a b : V} (l : leaf G a b) :
    leaf H a b := by
  have ne : a ∉ E := by
    intro ha
    obtain ⟨x,y,n,f,g,_⟩ := p.2 _ ha
    exact n ((l.2 _ (h f)).trans (l.2 _ (h g)).symm)
  obtain ⟨v,_,a'⟩ := p.1 a ne
  exact ⟨l.2 _ (h a') ▸ a',fun y f => l.2 y (h f)⟩

theorem template_unique (h : template G D) (sub : H ≤ G) (p : pairing H E) :
    D = E ∧ G = H := by
  have tips {x : V} (t : hasTip G x) : x ∈ E := by
    obtain ⟨_,l⟩ := t
    exact leaf_support (leaf_lifts sub p l) (pairing_cert p)
  have out (y : V) (ny : y ∉ D) : y ∉ E := by
    intro ye
    obtain ⟨x,z,n,a,b,xe,ze⟩ := p.2 _ ye
    exact n (h.2.2.2 _ ny _ _ (sub a) (sub b) (mt tips xe) (mt tips ze))
  have eq : D = E := by
    apply Subset.antisymm
    · intro x hx
      by_contra ne
      obtain ⟨y,hy,e⟩ := p.1 _ ne
      exact out y ((h.2.1 (sub e)).mp hx) hy
    · exact fun y hy => by_contra (fun ny => out _ ny hy)
  subst E
  have all {x y : V} (hx : x ∈ D) (a : G.Adj x y) : H.Adj x y := by
    by_cases l : leaf G y x
    · exact (leaf_lifts sub p l).1.symm
    obtain ⟨z,m⟩ := h.2.2.1 _ hx _ a l
    exact (two_force m sub p hx).1
  refine ⟨rfl,le_antisymm ?_ sub⟩
  intro x y a
  by_cases hx : x ∈ D
  · exact all hx a
  · exact (all ((h.2.1 a.symm).mpr hx) a.symm).symm

theorem template_min (h : template G D) : minimalDD G := by
  refine ⟨⟨D,h.1⟩,fun H sub ⟨_,p⟩ => (template_unique h sub p).2.le⟩

end Certified
