import Voltages
import Mathlib.Algebra.Field.ZMod
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Reachability in the derived bouquet, using only the forward arcs. -/
inductive Walk (xs : List V) (u : V) : V → Prop
  | refl : Walk xs u u
  | step {v x : V} : Walk xs u v → x ∈ xs → Walk xs u (v + x)

theorem walk_chain {xs : List V} {u v w : V}
    (a : Walk xs u v) (b : Walk xs v w) : Walk xs u w := by
  induction b with
  | refl => exact a
  | step _ hx ih => exact ih.step hx

theorem walk_repeat {xs : List V} {x : V} (h : ∀ u, Walk xs u (u + x))
    (n : ℕ) (u : V) : Walk xs u (u + n • x) := by
  induction n with
  | zero => simp; exact .refl
  | succ _ ih =>
    rw [succ_nsmul, ← add_assoc]
    exact walk_chain ih (h _)

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]

def sheets (xs : List V) := aggregate (⊥ : Plane (ZMod p) V) xs

theorem sheets_span (xs : List V) :
    sheets p xs = span (ZMod p) {x | x ∈ xs} := by
  apply le_antisymm
  · exact (aggregate_le _ _ _).2 ⟨bot_le, fun _ h => subset_span h⟩
  · exact span_le.mpr fun x h => ((aggregate_le _ (sheets p xs) xs).1 le_rfl).2 x h

theorem walk_add (xs : List V) (x : V) (hx : x ∈ sheets p xs) :
    ∀ u, Walk xs u (u + x) := by
  rw [sheets_span] at hx
  induction hx using span_induction with
  | mem _ h => exact fun _ => Walk.refl.step h
  | zero => intro; simp; exact .refl
  | add _ _ _ _ a b =>
    intro u
    rw [← add_assoc]
    exact walk_chain (a _) (b _)
  | smul a x _ ih =>
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
    exact walk_repeat ih _

theorem walk_iff (xs : List V) (u v : V) :
    Walk xs u v ↔ v - u ∈ sheets p xs := by
  constructor
  · intro h
    induction h with
    | refl => simp
    | @step v x _ hx ih =>
      rw [add_sub_right_comm]
      exact (sheets p xs).add_mem ih (((aggregate_le _ (sheets p xs) xs).1 le_rfl).2 x hx)
  · intro h
    simpa [add_comm] using walk_add p xs _ h u

theorem component_index (xs : List V) (u v : V) :
    Walk xs u v ↔ (Submodule.Quotient.mk v : V ⧸ sheets p xs) = Submodule.Quotient.mk u := by
  rw [Submodule.Quotient.eq, walk_iff p]

theorem connected_iff (xs : List V) :
    (∀ u v, Walk xs u v) ↔ sheets p xs = ⊤ := by
  constructor
  · intro h
    exact eq_top_iff.mpr fun v _ => by simpa using (walk_iff p _ _ _).mp (h 0 v)
  · intro h u v
    rw [walk_iff p, h]
    trivial

theorem component_count [Finite V] (xs : List V) :
    Nat.card (V ⧸ sheets p xs) = p ^ (finrank (ZMod p) V - ht (sheets p xs)) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
  unfold ht
  rw [← (sheets p xs).finrank_quotient_add_finrank]
  simp

theorem face_returns [Finite V] (v : V) :
    Nat.card (V ⧸ sheets p [v]) =
      p ^ (finrank (ZMod p) V - if v = 0 then 0 else 1) := by
  rw [component_count]
  simp [sheets, aggregate, ht_adjoin, show ht (⊥ : Plane (ZMod p) V) = 0 from by simp [ht]]

end Ramification
