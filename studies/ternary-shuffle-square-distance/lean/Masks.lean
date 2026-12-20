import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

namespace Twins
open Finset
variable {n m : ℕ} {α : Type} [LinearOrder α]

theorem ordered_eq {f g : Fin m → α} (a : StrictMono f) (b : StrictMono g)
    (mem : ∀ i, ∃ j, g j = f i) : f = g := by
  let s := univ.image g
  have c : s.card = m := by rw [show s = _ from rfl,card_image_of_injective _ b.injective,
    card_univ,Fintype.card_fin]
  have u : ∀ i, f i ∈ s := by
    intro i
    obtain ⟨j,e⟩ := mem i
    exact mem_image.mpr ⟨j,mem_univ _,e⟩
  have v : ∀ i, g i ∈ s := fun i => mem_image_of_mem _ (mem_univ _)
  exact (orderEmbOfFin_unique c u a).trans (orderEmbOfFin_unique c v b).symm

abbrev Mask (n m : ℕ) := {f : Fin m → Fin n // StrictMono f}

open scoped Classical

noncomputable def paint (i : Mask n m) (w : Fin m → Fin 8) (j : Fin n) :=
  if h : ∃ t, i.val t = j then some (w h.choose) else none

theorem paint_at (i : Mask n m) (w : Fin m → Fin 8) (t : Fin m) :
    paint i w (i.val t) = some (w t) := by
  have g : ∃ j, i.val j = i.val t := ⟨t,rfl⟩
  rw [paint,dite_eq_left g,i.property.injective g.choose_spec]

theorem paint_unique (i j : Mask n m) (x y : Fin m → Fin 8)
    (e : paint i x = paint j y) : i = j ∧ x = y := by
  have eq : i = j := by
    apply Subtype.ext
    apply ordered_eq i.property j.property
    intro t
    by_contra h
    have g := paint_at i x t
    rw [e,paint,dite_eq_right h] at g
    contradiction
  subst j
  refine ⟨rfl,?_⟩
  funext t
  have g := paint_at i x t
  rw [e,paint_at] at g
  exact (Option.some.inj g).symm

theorem mask_count (n m : ℕ) : Fintype.card (Mask n m) * 8^m ≤ 9^n := by
  let f := fun p : Mask n m × (Fin m → Fin 8) => paint p.1 p.2
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨a,b⟩ := paint_unique i j x y e
    exact Prod.ext a b
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

end Twins
