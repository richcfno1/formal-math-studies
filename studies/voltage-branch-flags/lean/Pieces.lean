import Charge
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

structure Piece (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  entries : List (Entry k V)
  total : Option V

def slots (ds : List (Piece k V)) := ds.flatMap Piece.entries

def seeded (H : Plane k V) (ds : List (Piece k V)) : Prop :=
  ∀ d ∈ ds, ∀ z, d.total = some z → z ∈ H

def pieceWords [Fintype V] (H : Plane k V) (d : Piece k V) : Finset (List V) :=
  match d.total with
  | none => lists H d.entries
  | some z => balanced H d.entries z

def pieceCount [Fintype k] (B : Plane k V) (r : ℕ) (d : Piece k V) : ℕ :=
  match d.total with
  | none => score B (fun _ => r) (registry d.entries)
  | some z => charged B r z d.entries

def jointWords [Fintype V] (H : Plane k V) : List (Piece k V) → Finset (List (List V))
  | [] => {[]}
  | d :: ds => prepend (pieceWords H d) (fun xs => jointWords (aggregate H xs) ds)

def productCount [Fintype k] (B : Plane k V) (r : ℕ) : List (Piece k V) → ℕ
  | [] => 1
  | d :: ds =>
      pieceCount B r d * productCount (aggregate B (poles d.entries)) (finish r d.entries) ds

theorem piece_order {d : Piece k V} {ds : List (Piece k V)} (ho : ordered (slots (d :: ds))) :
    ordered d.entries ∧ ordered (slots ds) ∧
    ∀ u ∈ d.entries, ∀ v ∈ slots ds, u.band.room ≤ v.band.room :=
  List.pairwise_append.mp ho

variable [Fintype V]

theorem piece_iff (H : Plane k V) (d : Piece k V) (xs : List V) :
    xs ∈ pieceWords H d ↔ xs ∈ lists H d.entries ∧ ∀ z, d.total = some z → xs.sum = z := by
  cases he : d.total <;> simp [pieceWords, balanced, he]

theorem piece_advance (H B : Plane k V) (d : Piece k V) (ds : List (Piece k V))
    (ho : ordered (slots (d :: ds))) (ha : alignedWith H B (slots (d :: ds)))
    {xs : List V} (hx : xs ∈ lists H d.entries) :
    alignedWith (aggregate H xs) (aggregate B (poles d.entries)) (slots ds) := by
  intro v hv
  exact align_after H B _ _ (ha v (List.mem_append_right _ hv))
    (fun u hu => (piece_order ho).2.2 u hu v hv) hx

omit [Fintype V] in
theorem seed_tail (H : Plane k V) (d : Piece k V) (ds : List (Piece k V))
    (hs : seeded H (d :: ds)) (xs : List V) : seeded (aggregate H xs) ds :=
  fun e he z hz => ((aggregate_le H _ xs).mp le_rfl).1 (hs e (by simp [he]) z hz)

theorem joint_iff (H : Plane k V) (d : Piece k V) (ds : List (Piece k V))
    (xs : List V) (ys : List (List V)) :
    xs :: ys ∈ jointWords H (d :: ds) ↔
    xs ∈ lists H d.entries ∧ (∀ z, d.total = some z → xs.sum = z) ∧
      ys ∈ jointWords (aggregate H xs) ds := by
  rw [jointWords, prepend_mem, piece_iff, and_assoc]

variable [Fintype k]

theorem piece_count (H B : Plane k V) (d : Piece k V)
    (ho : ordered d.entries) (ha : alignedWith H B d.entries)
    (hs : ∀ z, d.total = some z → z ∈ H) :
    (pieceWords H d).card = pieceCount B (ht H) d := by
  cases he : d.total with
  | none => simpa only [pieceWords, pieceCount, he] using lists_count H B d.entries ho ha
  | some z => simpa only [pieceWords, pieceCount, he] using
      charged_count H B z d.entries ho ha (hs _ he)

theorem factorization (H B : Plane k V) (ds : List (Piece k V))
    (ho : ordered (slots ds)) (ha : alignedWith H B (slots ds)) (hs : seeded H ds) :
    (jointWords H ds).card = productCount B (ht H) ds := by
  induction ds generalizing H B with
  | nil => simp [jointWords, productCount]
  | cons d ds ih =>
    have hp := piece_count H B d (piece_order ho).1
      (fun u hu => ha u (List.mem_append_left _ hu)) (hs d (by simp))
    rw [jointWords, productCount, prepend_card, ← hp, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro xs hx
    have h := ((piece_iff _ _ _).mp hx).1
    rw [ih _ _ (piece_order ho).2.1 (piece_advance H B d ds ho ha h) (seed_tail H d ds hs xs),
      lists_end _ _ h]

end Ramification
