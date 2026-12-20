import Deletions

/-! Classify every induced subgraph of the seventeen-vertex example. -/
namespace Squares

def Induced.comp {G H K : Graph} (e : Induced H G) (d : Induced K H) : Induced K G where
  f := e.f ∘ d.f
  inj := e.inj.comp d.inj
  adj := fun x y => (d.adj x y).trans (e.adj _ _)

namespace Example
variable {H : Graph}

theorem contains (e : Induced H graph) (a : ∀ i, ∃ x, e.f x = index i) :
    ∃ d : Induced core H, ∀ i, e.f (d.f i) = index i := by
  choose f p using a
  have v : Function.Injective f := by
    intro i j q
    apply inside.inj
    change index i = index j
    rw [← p,← p,q]
  have w : ∀ i j, core.adj i j = H.adj (f i) (f j) := by
    intro i j
    rw [e.adj,p,p]
  exact ⟨⟨f,v,w⟩,p⟩

theorem critical (e : Induced H graph) :
    ¬Line H ↔ ∀ i, ∃ x, e.f x = index i := by
  constructor
  · intro h i
    by_contra u
    exact h (missing e i fun x l => u ⟨x,l.symm⟩)
  · intro h u
    obtain ⟨d,_⟩ := contains e h
    exact impossible (u.pull d)

theorem unique (e : Induced H graph) :
    Forbidden H ↔ (∀ i, ∃ x, e.f x = index i) ∧ (∀ x, ∃ i, e.f x = index i) := by
  constructor
  · intro h
    have a := (critical e).mp h.1
    refine ⟨a,?_⟩
    obtain ⟨d,p⟩ := contains e a
    have s : Function.Surjective d.f := by
      by_contra u
      exact impossible (h.2 core d u)
    intro x
    obtain ⟨i,rfl⟩ := s x
    exact ⟨i,p i⟩
  · rintro ⟨a,b⟩
    refine ⟨(critical e).mpr a,?_⟩
    intro J d p
    by_contra u
    apply p
    intro x
    obtain ⟨i,q⟩ := b x
    obtain ⟨y,z⟩ := (critical (e.comp d)).mp u i
    exact ⟨y,e.inj (z.trans q.symm)⟩

theorem minimal : Forbidden core :=
  (unique inside).mpr ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩⟩

end Example
end Squares
