import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-! Counting labelled nonnegative integral defects of prescribed mass. -/

open Finset

namespace Bundle

/-- Weak compositions of a signed total, indexed by the vertices. -/
abbrev Weak (V : Type) [Fintype V] (h : ℤ) :=
  {x : V → ℤ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = h}

/-- Nonnegative coordinates allow a lossless change from integers to naturals. -/
noncomputable def weakEquiv (V : Type) [Fintype V] (h : ℤ) (hh : 0 ≤ h) :
    Weak V h ≃ Sym V h.toNat := by
  classical
  refine Equiv.trans ?_ (Sym.equivNatSumOfFintype V h.toNat).symm
  refine ⟨fun x => ⟨fun i => (x.val i).toNat, ?_⟩,
          fun y => ⟨fun i => (y.val i : ℤ), ?_⟩, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum, Int.toNat_of_nonneg hh]
    exact (sum_congr rfl fun i _ => Int.toNat_of_nonneg (x.property.1 i)).trans x.property.2
  · refine ⟨fun i => Int.natCast_nonneg _, ?_⟩
    rw [← Nat.cast_sum, y.property, Int.toNat_of_nonneg hh]
  · intro x
    exact Subtype.ext (funext fun i => Int.toNat_of_nonneg (x.property.1 i))
  · intro y
    exact Subtype.ext (funext fun i => Int.toNat_natCast (y.val i))

instance weakFinite (V : Type) [Fintype V] (h : ℤ) : Finite (Weak V h) := by
  classical
  by_cases hh : 0 ≤ h
  · exact Finite.of_equiv _ (weakEquiv V h hh).symm
  · have : IsEmpty (Weak V h) := ⟨fun x => hh <| x.property.2 ▸
      sum_nonneg fun i _ => x.property.1 i⟩
    infer_instance

theorem weak_count (V : Type) [Fintype V] [Nonempty V] (h : ℤ) (hh : 0 ≤ h) :
    Nat.card (Weak V h) = (Fintype.card V + h.toNat - 1).choose h.toNat := by
  classical
  rw [Nat.card_congr (weakEquiv V h hh), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

end Bundle
