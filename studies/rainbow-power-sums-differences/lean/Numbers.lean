import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace Rainbow
open scoped Classical
open Function


abbrev Equation (X : Type) := X → X → X → Prop

variable {X Y L M : Type} {E : Equation X} {F : Equation Y} {c : X → L} {r t : ℕ}

/-- Pairwise equalities that exclude a rainbow triple. -/
def Repeat (a b d : L) : Prop := a=b ∨ b=d ∨ a=d

def Free (E : Equation X) (c : X → L) : Prop :=
  ∀ x y z, E x y z → Repeat (c x) (c y) (c z)

def Forces (E : Equation X) (r : ℕ) : Prop :=
  ∀ c : X → Fin r, Surjective c → ¬ Free E c

theorem forces_large [Fintype X] (E : Equation X) :
    ∃ r : ℕ, 0<r ∧ Forces E r := by
  refine ⟨Fintype.card X+1,by omega,?_⟩
  intro c hs
  have := Fintype.card_le_of_surjective c hs
  rw [Fintype.card_fin] at this
  omega

/-- Least positive number of colours that forces a rainbow solution. -/
def rb [Fintype X] (E : Equation X) : ℕ := Nat.find (forces_large E)

theorem Repeat.map {a b d : L} (h : Repeat a b d) (f : L → M) :
    Repeat (f a) (f b) (f d) := by
  rcases h with h|h|h
  · exact Or.inl (congrArg f h)
  · exact Or.inr <| Or.inl (congrArg f h)
  · exact Or.inr <| Or.inr (congrArg f h)

theorem Free.map (hc : Free E c) (f : L → M) : Free E (f ∘ c) :=
  fun x y z he => (hc x y z he).map f

theorem coarsen {c : X → Fin t} (hc : Free E c) (hs : Surjective c)
    (hr : 0 < r) (ht : r ≤ t) : ¬ Forces E r := by
  let f : Fin t → Fin r := fun i => ⟨i.val % r,Nat.mod_lt _ hr⟩
  have he : Surjective f := fun i => ⟨i.castLE ht,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  exact fun h => h _ (he.comp hs) (hc.map f)

theorem rb_of_extremal [Fintype X] {c : X → Fin t} (hc : Free E c)
    (hs : Surjective c) (hu : Forces E (t+1)) : rb E = t+1 := by
  rw [rb,Nat.find_eq_iff]
  exact ⟨⟨by omega,hu⟩,fun _ h ⟨hr,hf⟩ => coarsen hc hs hr (by omega) hf⟩

theorem rb_transport [Fintype X] [Fintype Y] (f : X ≃ Y)
    (h : ∀ x y z, E x y z ↔ F (f x) (f y) (f z)) : rb E = rb F := by
  have he : Forces E = Forces F := by
    funext r
    apply propext
    constructor
    · intro hu d hd hf
      exact hu (d ∘ f) (hd.comp f.surjective) (fun x y z hx =>
        hf _ _ _ ((h x y z).mp hx))
    · intro hu d hd hf
      apply hu (d ∘ f.symm) (hd.comp f.symm.surjective)
      intro x y z hx
      exact hf _ _ _ ((h _ _ _).mpr (by simpa))
  exact le_antisymm
    (Nat.find_min' (forces_large E) (by rw [he];exact Nat.find_spec (forces_large F)))
    (Nat.find_min' (forces_large F) (by rw [← he];exact Nat.find_spec (forces_large E)))

theorem third (hr : 3 ≤ r) (a b : Fin r) : ∃ d, d≠a ∧ d≠b := by
  have h : ({a,b} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
    have hu := Finset.card_insert_le a ({b} : Finset (Fin r))
    simp only [Finset.card_singleton] at hu
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨d,by simpa using hd⟩

theorem Repeat.force {a b d : L} (h : Repeat a b d) (ha : d≠a) (hb : d≠b) : a=b :=
  h.resolve_right (fun v => v.elim (Ne.symm hb) (Ne.symm ha))

end Rainbow
