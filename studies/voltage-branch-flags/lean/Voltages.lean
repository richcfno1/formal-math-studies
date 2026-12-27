import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

abbrev Plane (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  Submodule k V

def ht (H : Plane k V) : ℕ := finrank k H

def adjoin (H : Plane k V) (x : V) : Plane k V := H ⊔ k ∙ x

def aggregate (H : Plane k V) : List V → Plane k V
  | [] => H
  | x :: xs => aggregate (adjoin H x) xs

theorem adjoin_le {H J : Plane k V} {x : V} :
    adjoin H x ≤ J ↔ H ≤ J ∧ x ∈ J := by
  rw [adjoin, sup_le_iff, span_singleton_le_iff_mem]

theorem adjoin_of_mem {H : Plane k V} {x : V} (h : x ∈ H) : adjoin H x = H :=
  le_antisymm (adjoin_le.mpr ⟨le_rfl, h⟩) le_sup_left

theorem into_adjoin (H : Plane k V) (x : V) : x ∈ adjoin H x :=
  (adjoin_le.mp le_rfl).2

theorem adjoin_exchange (H L : Plane k V) (x : V) :
    adjoin H x ⊔ L = adjoin (H ⊔ L) x := by
  simp only [adjoin, sup_right_comm]

theorem adjoin_coset {H L : Plane k V} {x a : V} (hx : x - a ∈ L) :
    adjoin H x ⊔ L = adjoin H a ⊔ L := by
  rw [adjoin_exchange, adjoin_exchange]
  apply le_antisymm
  · refine adjoin_le.mpr ⟨le_sup_left, ?_⟩
    have h : x - a ∈ adjoin (H ⊔ L) a := (le_sup_right.trans le_sup_left : L ≤ _) hx
    simpa using (adjoin (H ⊔ L) a).add_mem h (into_adjoin _ a)
  · refine adjoin_le.mpr ⟨le_sup_left, ?_⟩
    have h : x - a ∈ adjoin (H ⊔ L) x := (le_sup_right.trans le_sup_left : L ≤ _) hx
    simpa using (adjoin (H ⊔ L) x).sub_mem (into_adjoin _ x) h

theorem aggregate_le (H J : Plane k V) (xs : List V) :
    aggregate H xs ≤ J ↔ H ≤ J ∧ ∀ x ∈ xs, x ∈ J := by
  induction xs generalizing H with
  | nil => simp [aggregate]
  | cons _ _ ih => simp [aggregate, ih, adjoin_le, and_assoc]

theorem aggregate_append (H : Plane k V) (xs ys : List V) :
    aggregate H (xs ++ ys) = aggregate (aggregate H xs) ys := by
  induction xs generalizing H <;> simp_all [aggregate]

theorem ht_adjoin [Module.Finite k V] (H : Plane k V) (x : V) :
    ht (adjoin H x) = if x ∈ H then ht H else ht H + 1 := by
  split
  · rw [adjoin_of_mem (by assumption)]
  · exact finrank_sup_span_singleton (by assumption)

theorem ht_meet [Module.Finite k V] (H L : Plane k V) :
    ht (H ⊓ L) = ht H + ht L - ht (H ⊔ L) := by
  unfold ht
  rw [← finrank_sup_add_finrank_inf_eq]
  omega

theorem card_plane [Fintype k] [Fintype V] (H : Plane k V) :
    (Finset.univ.filter fun x => x ∈ H).card = Fintype.card k ^ ht H := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank (K := k) (V := H)

end Ramification
