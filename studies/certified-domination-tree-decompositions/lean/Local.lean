import Criterion

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false

/-- On an allowed component these are precisely the star centres or
the vertices inserted in the subdivision. -/
def selected (G : SimpleGraph V) (x : V) : Prop :=
  hasTip G x ∨ ∀ w, G.Adj x w → ¬ hasTip G w

def canonical (G : SimpleGraph V) : Finset V := {x | selected G x}

@[simp] theorem in_canonical (x : V) : x ∈ canonical G ↔ selected G x := by
  simp [canonical]

def localRule (G : SimpleGraph V) (x : V) : Prop :=
  (selected G x → twoOut G (canonical G) x ∧
    ∀ y, G.Adj x y → ¬ selected G y ∧ (¬ leaf G y x → ∃ z, middle G x y z)) ∧
  (¬ selected G x → (∃ y, G.Adj x y) ∧ (∀ y, G.Adj x y → selected G y) ∧
    ∀ a b, G.Adj x a → G.Adj x b → ¬ hasTip G a → ¬ hasTip G b → a = b)

theorem from_local (h : ∀ x, localRule G x) : template G (canonical G) := by
  have red {x : V} (mx : x ∈ canonical G) := (h x).1 ((in_canonical _).mp mx)
  have blue {x : V} (nx : x ∉ canonical G) := (h x).2 (mt (in_canonical _).mpr nx)
  refine ⟨⟨?_,fun _ m => (red m).1⟩,?_,?_,fun _ n => (blue n).2.2⟩
  · intro x n
    obtain ⟨y,e⟩ := (blue n).1
    exact ⟨y,(in_canonical _).mpr ((blue n).2.1 _ e),e⟩
  · intro x y a
    exact ⟨fun m => mt (in_canonical _).mp ((red m).2 _ a).1,
      fun n => (in_canonical _).mpr ((blue n).2.1 _ a.symm)⟩
  · intro x m y a
    exact ((red m).2 _ a).2

variable {x y a b c d : V}

theorem mid_not_leaf (m : middle G x a b) (z : V) : ¬ leaf G x z := by
  intro l
  exact m.1 ((l.2 _ m.2.1).trans (l.2 _ m.2.2.1).symm)

theorem leaf_local (l : leaf G y x) (n : ¬ leaf G x y) : ¬ selected G y ∧ localRule G y := by
  have t : hasTip G x := ⟨y,l⟩
  have ny : ¬ selected G y := by
    rintro (⟨z,hz⟩|p)
    · exact n (l.2 _ hz.1.symm ▸ hz)
    · exact p x l.1 t
  exact ⟨ny,fun z => (ny z).elim,fun _ => ⟨⟨_,l.1⟩,fun z e => l.2 _ e ▸ Or.inl t,
    fun _ _ e f _ _ => (l.2 _ e).trans (l.2 _ f).symm⟩⟩

theorem mid_local (m : middle G x a b) (sx : selected G x)
    (na : ¬ selected G a) (nb : ¬ selected G b) : localRule G x := by
  refine ⟨fun _ => ⟨⟨a,b,m.1,m.2.1,m.2.2.1,mt (in_canonical _).mp na,
    mt (in_canonical _).mp nb⟩,?_⟩,fun n => (n sx).elim⟩
  intro y e
  rcases m.2.2.2 _ e with rfl|rfl
  · exact ⟨na,fun _ => ⟨_,m⟩⟩
  · exact ⟨nb,fun _ => ⟨_,m.1.symm,m.2.2.1,m.2.1,fun _ f => (m.2.2.2 _ f).symm⟩⟩

theorem twig_local (tw : twig G c x) (nc : ¬ selected G c) :
    localRule G x ∧ ∀ z, G.Adj x z → z = c ∨ (leaf G z x ∧ localRule G z) := by
  obtain ⟨b,m,l⟩ := tw
  obtain ⟨nb,lb⟩ := leaf_local l (mid_not_leaf m b)
  refine ⟨mid_local m (Or.inl ⟨b,l⟩) nc nb,fun z e => ?_⟩
  rcases m.2.2.2 _ e with h|rfl
  · exact Or.inl h
  · exact Or.inr ⟨l,lb⟩

theorem no_tip (h : ∀ y, G.Adj x y → ¬ leaf G y x)
    (t : ∃ y, G.Adj x y ∧ hasTip G y) : ¬ selected G x := by
  rintro (⟨w,l⟩|f)
  · exact h w l.1.symm l
  · obtain ⟨w,e,r⟩ := t
    exact f _ e r

theorem end_local {q : V} (h : endBundle G c q) (m : middle G q c d) :
    ¬ selected G c := by
  apply no_tip
  · intro y e
    by_cases eq : y = q
    · subst y; exact mid_not_leaf m c
    obtain ⟨_,my,_⟩ := h.2 _ eq e
    exact mid_not_leaf my c
  obtain ⟨w,n,e⟩ := h.1
  obtain ⟨z,_,l⟩ := h.2 _ n e
  exact ⟨w,e,_,l⟩

theorem bundle_local {q : V} (h : endBundle G c q) (nc : ¬ selected G c)
    (sq : selected G q) : localRule G c := by
  have off {w : V} (e : G.Adj c w) (n : w ≠ q) : hasTip G w := by
    obtain ⟨z,_,l⟩ := h.2 _ n e
    exact ⟨z,l⟩
  obtain ⟨w,_,e⟩ := h.1
  refine ⟨fun s => (nc s).elim,fun _ => ⟨⟨_,e⟩,?_,?_⟩⟩
  · intro y a
    by_cases eq : y = q
    · exact eq.symm ▸ sq
    exact Or.inl (off a eq)
  intro a b x y nx ny
  exact (by_contra fun n => nx (off x n) : a = q).trans
    (by_contra fun n => ny (off y n) : b = q).symm
end Certified
