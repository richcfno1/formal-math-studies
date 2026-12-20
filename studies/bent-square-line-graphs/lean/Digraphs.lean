import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Oriented simple graphs and the underlying graph of the directed line graph. -/
namespace Squares

structure Graph where
  V : Type
  finite : Fintype V
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

attribute [instance] Graph.finite

structure Directed where
  V : Type
  finite : Finite V
  arc : V → V → Prop
  orient : ∀ x y, arc x y → ¬arc y x

def Directed.Edge (D : Directed) := {p : D.V × D.V // D.arc p.1 p.2}

def Directed.meet (D : Directed) (p q : D.Edge) : Prop :=
  p.val.2 = q.val.1 ∨ q.val.2 = p.val.1

def Line (G : Graph) : Prop :=
  ∃ D : Directed, ∃ e : G.V ≃ D.Edge, ∀ x y, G.adj x y ↔ D.meet (e x) (e y)

structure Induced (H G : Graph) where
  f : H.V → G.V
  inj : Function.Injective f
  adj : ∀ x y, H.adj x y = G.adj (f x) (f y)

def Forbidden (G : Graph) : Prop :=
  ¬Line G ∧ ∀ (H : Graph) (e : Induced H G), ¬Function.Surjective e.f → Line H

structure Model (G : Graph) (D : Type) where
  t : G.V → D
  h : G.V → D
  unique : ∀ x y, t x = t y → h x = h y → x = y
  orient : ∀ x y, h x = t y → h y ≠ t x
  adj : ∀ x y, G.adj x y ↔ h x = t y ∨ h y = t x

variable {G H : Graph} {D : Type}

namespace Model

def digraph (M : Model G D) [Finite D] : Directed where
  V := D
  finite := inferInstance
  arc := fun p q => ∃ x, M.t x = p ∧ M.h x = q
  orient := by
    rintro _ _ ⟨x,rfl,rfl⟩ ⟨y,a,b⟩
    exact M.orient x y a.symm b

def edge (M : Model G D) [Finite D] (x : G.V) : M.digraph.Edge :=
  ⟨(M.t x,M.h x),x,rfl,rfl⟩

theorem line (M : Model G D) [Finite D] : Line G := by
  have e : Function.Bijective M.edge := by
    constructor
    · intro x y p
      exact M.unique x y (congrArg Prod.fst (congrArg Subtype.val p))
        (congrArg Prod.snd (congrArg Subtype.val p))
    · rintro ⟨p,x,h,l⟩
      exact ⟨x,Subtype.ext (Prod.ext h l)⟩
  exact ⟨M.digraph,Equiv.ofBijective _ e,M.adj⟩

def pull (M : Model G D) (e : Induced H G) : Model H D where
  t := fun x => M.t (e.f x)
  h := fun x => M.h (e.f x)
  unique := fun _ _ u v => e.inj (M.unique _ _ u v)
  orient := fun _ _ => M.orient _ _
  adj := fun x y => by rw [e.adj]; exact M.adj _ _

theorem diff (M : Model G D) (x : G.V) : M.h x ≠ M.t x :=
  fun p => M.orient x x p p

end Model

theorem Line.model (a : Line G) : ∃ (D : Type) (_ : Finite D), Nonempty (Model G D) := by
  obtain ⟨d,e,q⟩ := a
  refine ⟨d.V,d.finite,⟨⟨fun x => (e x).val.1,fun x => (e x).val.2,?_,?_,q⟩⟩⟩
  · intro x y p r
    exact e.injective (Subtype.ext (Prod.ext p r))
  · intro x y p r
    apply d.orient _ _ (e x).property
    rw [← r,p]
    exact (e y).property

theorem Line.pull (a : Line G) (e : Induced H G) : Line H := by
  obtain ⟨_,_,⟨M⟩⟩ := a.model
  exact (M.pull e).line

end Squares
