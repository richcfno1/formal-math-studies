import Targets
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

structure Entry (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  band : Band k V
  height : ℕ

def row (u : Entry k V) : Test k V := ⟨.loose u.band, fun _ => u.height⟩

def registry (us : List (Entry k V)) := us.map row

def finish (r : ℕ) : List (Entry k V) → ℕ
  | [] => r
  | u :: us => finish u.height us

def poles (us : List (Entry k V)) : List V := us.map fun u => u.band.pole

def ordered (us : List (Entry k V)) : Prop :=
  us.Pairwise fun u v => u.band.room ≤ v.band.room

def alignedWith (H B : Plane k V) (us : List (Entry k V)) : Prop :=
  ∀ u ∈ us, H ⊔ u.band.room = B ⊔ u.band.room

theorem registry_watch (us : List (Entry k V)) : watch (registry us) = [⊥] := by
  induction us with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem registry_follows (us : List (Entry k V)) (ho : ordered us) :
    (registry us).Pairwise follows := by
  apply List.pairwise_map.mpr
  refine ho.imp ?_
  intro a b h x y hx hy
  cases hx
  cases hy
  exact h

theorem registry_aligned (H B : Plane k V) (us : List (Entry k V))
    (ha : alignedWith H B us) : aligned H B (registry us) := by
  intro t ht b he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  cases he
  exact ha u hu

theorem registry_last (us : List (Entry k V)) (r : ℕ) :
    lastRecord (fun _ => r) (registry us) ⊥ = finish r us := by
  induction us generalizing r with
  | nil => rfl
  | cons u us ih => exact ih _

variable [Fintype V]

def lists (H : Plane k V) (us : List (Entry k V)) := words H (registry us)

theorem lists_step (H : Plane k V) (u : Entry k V) (us : List (Entry k V)) (x : V) (xs : List V) :
    x :: xs ∈ lists H (u :: us) ↔
      allowed u.band x ∧ ht (adjoin H x) = u.height ∧ xs ∈ lists (adjoin H x) us := by
  change x :: xs ∈ words H (row u :: registry us) ↔ _
  rw [words_cons, registry_watch]
  simp [row, values, mem_bins, records, signature, lists, eq_comm]

theorem lists_end (H : Plane k V) (us : List (Entry k V))
    {xs : List V} (h : xs ∈ lists H us) :
    ht (aggregate H xs) = finish (ht H) us := by
  rw [← registry_last]
  exact terminal_height _ _ _ (by simp [registry_watch, records, signature]) h

theorem lists_len (H : Plane k V) (us : List (Entry k V))
    {xs : List V} (h : xs ∈ lists H us) : xs.length = us.length := by
  simpa [registry] using words_len h

theorem lists_count [Fintype k] (H B : Plane k V) (us : List (Entry k V))
    (ho : ordered us) (ha : alignedWith H B us) :
    (lists H us).card = score B (fun _ => ht H) (registry us) := by
  exact transfer _ _ _ _ (registry_follows _ ho)
    (by simp [registry_watch, records, signature]) (registry_aligned _ _ _ ha)

end Ramification
