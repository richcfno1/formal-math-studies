import Lifts
import Pieces
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem finish_append (r : ℕ) (u v : List (Entry k V)) :
    finish r (u ++ v) = finish (finish r u) v := by
  induction u generalizing r with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem joint_height [Fintype V] (H : Plane k V) (ds : List (Piece k V))
    {ys : List (List V)} (h : ys ∈ jointWords H ds) :
    ht (aggregate H ys.flatten) = finish (ht H) (slots ds) := by
  induction ds generalizing H ys with
  | nil =>
    have : ys = [] := by simpa [jointWords] using h
    rw [this]
    rfl
  | cons d ds ih =>
    cases ys with
    | nil => simp [jointWords, prepend] at h
    | cons xs ys =>
      obtain ⟨hx, _, hy⟩ := (joint_iff _ _ _ _ _).mp h
      rw [List.flatten_cons, aggregate_append, ih _ hy, lists_end _ _ hx]
      exact (finish_append _ _ _).symm

theorem joint_count [Fintype V] [Fintype k] (H : Plane k V) (ds : List (Piece k V))
    (ho : ordered (slots ds)) (hs : seeded H ds) :
    (jointWords H ds).card = productCount H (ht H) ds :=
  factorization H H ds ho (fun _ _ => rfl) hs

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Fintype V]

def transitiveWords (ds : List (Piece (ZMod p) V)) : Finset (List (List V)) :=
  (jointWords ⊥ ds).filter fun ys => ∀ u v, Walk ys.flatten u v

theorem component_profile (ds : List (Piece (ZMod p) V))
    {ys : List (List V)} (hy : ys ∈ jointWords ⊥ ds) :
    Nat.card (V ⧸ sheets p ys.flatten) = p ^ (finrank (ZMod p) V - finish 0 (slots ds)) := by
  have h : ht (⊥ : Plane (ZMod p) V) = 0 := by simp [ht]
  rw [component_count, sheets, joint_height _ _ hy, h]

theorem joint_connected (ds : List (Piece (ZMod p) V))
    {ys : List (List V)} (hy : ys ∈ jointWords ⊥ ds) :
    (∀ u v, Walk ys.flatten u v) ↔ finish 0 (slots ds) = finrank (ZMod p) V := by
  have h : ht (⊥ : Plane (ZMod p) V) = 0 := by simp [ht]
  rw [connected_iff p, ← h, ← joint_height _ _ hy]
  constructor
  · intro he
    change ht (sheets p ys.flatten) = _
    rw [he, ht, finrank_top]
  · intro he
    exact Submodule.eq_top_of_finrank_eq he

theorem transitive_count (ds : List (Piece (ZMod p) V))
    (ho : ordered (slots ds)) (hs : seeded ⊥ ds) :
    (transitiveWords p ds).card =
      if finish 0 (slots ds) = finrank (ZMod p) V then productCount ⊥ 0 ds else 0 := by
  have h : ht (⊥ : Plane (ZMod p) V) = 0 := by simp [ht]
  rw [transitiveWords, Finset.filter_congr (fun _ hy => joint_connected p ds hy)]
  by_cases he : finish 0 (slots ds) = finrank (ZMod p) V
  · simp [he, joint_count _ _ ho hs, h]
  · simp [he]

end Ramification
