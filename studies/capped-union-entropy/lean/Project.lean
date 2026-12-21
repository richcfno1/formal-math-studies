import Above
import Mathlib.Data.Fintype.Perm

/-! # Retaining the data bits on which a position can write -/

namespace Capped

open Finset

def Transitive {I : Type} [DecidableEq I] (F : Family I) : Prop :=
  ∀ i j : I, ∃ e : Equiv.Perm I, e i = j ∧ ∀ x ∈ F, x.image e ∈ F

def Separates {I : Type} [DecidableEq I] (F : Family I) : Prop :=
  ∀ i j : I, i ≠ j → ∃ x ∈ F, i ∈ x ∧ j ∉ x

namespace Symmetric

abbrev Point (J : Type) [DecidableEq J] (s k : ℕ) :=
  {p : (J × Finset J) × Fin k // p.1.2.card = s ∧ p.1.1 ∈ p.1.2}

variable {J : Type} [Fintype J] [DecidableEq J] (s k : ℕ)

def project (x : Finset (Ground J k)) : Finset (Point J s k) :=
  univ.filter fun p => Sum.inr p.val ∈ x

@[simp] theorem mem_project (x : Finset (Ground J k)) (p : Point J s k) :
    p ∈ project s k x ↔ Sum.inr p.val ∈ x := by simp [project]

def reduced (J : Type) [Fintype J] [DecidableEq J] (s k : ℕ) : Family (Point J s k) :=
  (layers J s k).image (project s k)

theorem project_union (x y : Finset (Ground J k)) :
    project s k (x ∪ y) = project s k x ∪ project s k y := by
  ext p
  simp

theorem project_inj (T : Finset J) :
    Set.InjOn (project (J := J) s k) (layer s k T : Set _) := by
  intro x hx y hy he
  have imp (a b : Finset (Ground J k)) (ha : a ∈ layer s k T)
      (hb : b ∈ layer s k T) (heq : project s k a = project s k b) : a ⊆ b := by
    intro p hp
    rcases mem_union.mp (((mem_layer s k).mp ha).2 hp) with h | h
    · exact ((mem_layer s k).mp hb).1 h
    rcases p with j | ⟨⟨i,U⟩,r⟩
    · exact (marker_bits _ _ _ _ h).elim
    obtain ⟨hi,hu,ht⟩ := (data_bits _ _ _ _ _ _).mp h
    let q : Point J s k := ⟨((i,U),r),hu,ht hi⟩
    exact (mem_project s k b q).mp (heq ▸ (mem_project s k a q).mpr hp)
  exact Subset.antisymm (imp _ _ hx hy he) (imp _ _ hy hx he.symm)

theorem proj_card (h : Fintype.card J = 2*s) (j : J) :
    ((primary s j).image (project s (reps s))).card = 2^width s := by
  exact (card_image_of_injOn (project_inj s (reps s) {j})).trans (primary_card s h j)

end Symmetric
end Capped
