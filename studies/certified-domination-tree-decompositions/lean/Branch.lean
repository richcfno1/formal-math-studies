import Journal

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

variable {D : Finset V}

def crosses (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (x ∈ D ↔ y ∉ D)

def hasTip (G : SimpleGraph V) (x : V) : Prop := ∃ z, leaf G z x

/-- A local description of the allowed components, with D marking star centres
and the vertices inserted by subdivision. -/
def template (G : SimpleGraph V) (D : Finset V) : Prop :=
  pairing G D ∧ crosses G D ∧
  (∀ x ∈ D, ∀ y, G.Adj x y → ¬ leaf G y x → ∃ z, middle G x y z) ∧
  ∀ y ∉ D, ∀ x z, G.Adj y x → G.Adj y z → ¬ hasTip G x → ¬ hasTip G z → x = z

theorem leaf_support {x y : V} (h : leaf G x y) (d : certified G D) : y ∈ D := by
  by_cases hx : x ∈ D
  · rcases d.2 x hx with all|⟨a,b,n,p,q,_⟩
    · exact all _ h.1
    · exact (n ((h.2 _ p).trans (h.2 _ q).symm)).elim
  obtain ⟨w,hw,e⟩ := d.1 _ hx
  exact h.2 _ e ▸ hw

theorem leaf_out {x y : V} (h : leaf G x y) (d : pairing G D) : x ∉ D := by
  intro hx
  obtain ⟨a,b,n,p,q,_⟩ := d.2 x hx
  exact n ((h.2 _ p).trans (h.2 _ q).symm)

theorem two_force {a b x : V} (s : middle G x a b) (h : H ≤ G)
    (p : pairing H D) (hx : x ∈ D) :
    H.Adj x a ∧ H.Adj x b ∧ a ∉ D ∧ b ∉ D := by
  obtain ⟨y,z,n,f,g,hy,hz⟩ := p.2 _ hx
  rcases s.2.2.2 _ (h f) with rfl|rfl <;> rcases s.2.2.2 _ (h g) with e|e <;>
    subst_vars <;> first | contradiction | exact ⟨f,g,hy,hz⟩ | exact ⟨g,f,hz,hy⟩

theorem template_shape (h : template G D) : good G := by
  have out {y x : V} (e : G.Adj y x) (hx : x ∈ D) : y ∉ D :=
    (h.2.1 e.symm).mp hx
  have red {y x : V} (e : G.Adj y x) (hy : y ∉ D) : x ∈ D :=
    (h.2.1 e.symm).mpr hy
  have classify {c x : V} (e : G.Adj c x) (hc : c ∉ D) (nc : ¬ leaf G c x) :
      twig G c x ∨ ¬ hasTip G x := by
    obtain ⟨z,hz⟩ := h.2.2.1 _ (red e hc) _ e.symm nc
    by_cases p : hasTip G x
    · obtain ⟨w,hw⟩ := p
      rcases hz.2.2.2 w hw.1.symm with rfl|rfl
      · exact (nc hw).elim
      exact Or.inl ⟨_,hz,hw⟩
    · exact Or.inr p
  have bundle {c x : V} (e : G.Adj c x) (hc : c ∉ D)
      (nc : ¬ leaf G c x) (nx : ¬ hasTip G x) : endBundle G c x := by
    constructor
    · by_contra! bad
      exact nc ⟨e,fun v a => by_contra (fun ne => bad v ne a)⟩
    intro v ne a
    have nl : ¬ leaf G c v := fun l => ne (l.2 x e).symm
    exact (classify a hc nl).resolve_right fun nv => ne (h.2.2.2 _ hc _ _ a e nv nx)
  intro v
  obtain ⟨x,hx,p⟩ : ∃ x ∈ D, G.Reachable v x := by
    by_cases hv : v ∈ D
    · exact ⟨v,hv,.refl _⟩
    obtain ⟨x,hx,e⟩ := h.1.1 _ hv
    exact ⟨x,hx,e.reachable⟩
  by_cases all : ∀ c, G.Adj x c → leaf G c x
  · obtain ⟨a,b,n,l,r,_⟩ := h.1.2 _ hx
    exact ⟨x,p,Or.inl ⟨⟨a,b,n,l,r⟩,all⟩⟩
  push Not at all
  obtain ⟨c,ec,nc⟩ := all
  have hc := out ec.symm hx
  refine ⟨c,p.trans ec.reachable,Or.inr ?_⟩
  by_cases one : ∀ z, G.Adj c z → twig G c z
  · exact Or.inl ⟨⟨_,ec.symm⟩,one⟩
  push Not at one
  obtain ⟨q,eq,nq⟩ := one
  have nl : ¬ leaf G c q := by
    intro l
    exact nc ((l.2 x ec.symm).symm ▸ l)
  have nt := (classify eq hc nl).resolve_left nq
  obtain ⟨d,md⟩ := h.2.2.1 _ (red eq hc) _ eq.symm nl
  have nd : ¬ leaf G d q := fun l => nt ⟨_,l⟩
  exact Or.inr ⟨q,d,md,bundle eq hc nl nt,
    bundle md.2.2.1.symm (out md.2.2.1.symm (red eq hc)) nd nt⟩
end Certified
