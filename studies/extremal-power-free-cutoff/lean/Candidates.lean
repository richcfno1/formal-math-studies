import Insert
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Image

namespace Powers
open List
variable {n : ℕ} {β : Cut}

abbrev Word (n : ℕ) := List (Fin n)
abbrev Choice (w : Word n) := Fin (w.length+1) × Fin n

def extend (w : Word n) (s : Choice w) := insertAt w s.1.val s.2

def extensions (w : Word n) : Finset (Word n) :=
  Finset.univ.image (extend w)

theorem extensions_spec {w z : Word n} :
    z∈extensions w ↔ ∃ g, Insertion w z g := by
  constructor
  · intro e
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp e
    exact ⟨s.1.val,insertAt_spec _ (by omega) _⟩
  · rintro ⟨g,x,y,a,rfl,rfl,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(⟨x.length,by simp;omega⟩,a),Finset.mem_univ _,?_⟩
    simp [extend,insertAt]

def same (w : Word n) (i : Fin w.length) : Choice w := (i.castSucc,w[i])

def canonical (w : Word n) : Finset (Choice w) :=
  Finset.univ \ (Finset.univ.image (same w))

theorem different {w : Word n} {s : Choice w} (h : s∈canonical w) :
    w[s.1.val]? ≠ some s.2 := by
  intro e
  obtain ⟨l,t⟩ := List.getElem?_eq_some_iff.mp e
  apply (Finset.mem_sdiff.mp h).2
  apply Finset.mem_image.mpr
  exact ⟨⟨_,l⟩,Finset.mem_univ _,Prod.ext (Fin.ext rfl) t⟩

theorem ordered {w : Word n} {s t : Choice w} (h : s∈canonical w)
    (k : s.1.val<t.1.val) : extend w s≠extend w t := by
  intro e
  have g := insertAt_spec w (g:=t.1.val) (by omega) t.2
  have d := g.left k
  change (extend w t)[s.1.val]?=_ at d
  rw [←e,extend,insertAt_at _ (by omega)] at d
  exact different h d.symm

theorem canonical_injective (w : Word n) : Set.InjOn (extend w) (canonical w) := by
  intro s h t k e
  rcases Nat.lt_trichotomy s.1.val t.1.val with l|l|l
  · exact False.elim (ordered h l e)
  · refine Prod.ext (Fin.ext l) ?_
    have u := congrArg (fun v => v[s.1.val]?) e
    change (insertAt w s.1.val s.2)[s.1.val]?=(insertAt w t.1.val t.2)[s.1.val]? at u
    rw [insertAt_at _ (by omega),l,insertAt_at _ (by omega)] at u
    exact Option.some.inj u
  · exact False.elim (ordered k l e.symm)

theorem extension_count (w : Word n) :
    (w.length+1)*n-w.length≤(extensions w).card := by
  have h : (canonical w).image (extend w) ⊆ extensions w :=
    Finset.image_mono (extend w) (Finset.subset_univ _)
  have g := Finset.card_le_card h
  rw [Finset.card_image_of_injOn (canonical_injective w),canonical,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at g
  have t := Finset.card_image_le (s:=Finset.univ) (f:=same w)
  simp only [Choice,Fintype.card_prod,Fintype.card_fin,Finset.card_univ] at g t
  omega
end Powers
