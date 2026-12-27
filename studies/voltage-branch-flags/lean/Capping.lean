import Snoc
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def balanced [Fintype V] (H : Plane k V) (us : List (Entry k V)) (z : V) : Finset (List V) :=
  (lists H us).filter fun xs => xs.sum = z

/-- Appending the uniquely determined last branch voltage. -/
def cap (z : V) (xs : List V) : List V := xs ++ [z - xs.sum]

theorem cap_injective (z : V) : Function.Injective (cap z) := by
  intro x y h
  simpa [cap] using congrArg List.dropLast h

def usable [Fintype V] (H : Plane k V) (us : List (Entry k V))
    (u : Entry k V) (z : V) : Finset (List V) :=
  (lists H us).filter fun xs => u.band.punctured = true → xs.sum ≠ z

def gate (r : ℕ) (us : List (Entry k V)) (u : Entry k V) (z : V) : Prop :=
  finish r us = u.height ∧ z - (poles us).sum - u.band.pole ∈ u.band.room

variable [Fintype V]

theorem cap_condition (H : Plane k V) (us : List (Entry k V)) (u : Entry k V)
    (z : V) (hz : z ∈ H) (hu : ∀ v ∈ us, v.band.room ≤ u.band.room)
    {xs : List V} (hx : xs ∈ lists H us) :
    cap z xs ∈ lists H (us ++ [u]) ↔
      gate (ht H) us u z ∧ (u.band.punctured = true → xs.sum ≠ z) := by
  have hs := sum_poles H us _ hu hx
  have hc : z - xs.sum ∈ aggregate H xs :=
    (aggregate H xs).sub_mem (((aggregate_le H _ xs).mp le_rfl).1 hz) (sum_contained _ _)
  have he : z - xs.sum - u.band.pole ∈ u.band.room ↔
      z - (poles us).sum - u.band.pole ∈ u.band.room := by
    constructor
    · intro h
      convert u.band.room.add_mem h hs using 1
      abel
    · intro h
      convert u.band.room.sub_mem h hs using 1
      abel
  rw [cap, lists_snoc, adjoin_of_mem hc, lists_end _ _ hx, allowed, he, gate]
  simp only [hx, true_and, sub_ne_zero, ne_comm (a := z)]
  tauto

theorem closing_image (H : Plane k V) (us : List (Entry k V)) (u : Entry k V)
    (z : V) (hz : z ∈ H) (hu : ∀ v ∈ us, v.band.room ≤ u.band.room) :
    balanced H (us ++ [u]) z =
      if gate (ht H) us u z then (usable H us u z).image (cap z) else ∅ := by
  ext ys
  rw [balanced, Finset.mem_filter]
  constructor
  · rintro ⟨hy, he⟩
    obtain ⟨xs, x, rfl, hx, _, _⟩ := lists_last H us u hy
    simp only [List.sum_append, List.sum_singleton] at he
    have hx' : x = z - xs.sum := by rw [← he]; abel
    rw [hx'] at hy ⊢
    obtain ⟨hg, hm⟩ := (cap_condition H us u z hz hu hx).mp hy
    rw [ite_eq_left hg]
    exact Finset.mem_image.mpr ⟨xs, Finset.mem_filter.mpr ⟨hx, hm⟩, rfl⟩
  · split
    next hg =>
      intro hy
      obtain ⟨xs, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx', hm⟩ := Finset.mem_filter.mp hx
      exact ⟨(cap_condition H us u z hz hu hx').mpr ⟨hg, hm⟩, by simp [cap]⟩
    next => simp

theorem closing_card (H : Plane k V) (us : List (Entry k V)) (u : Entry k V)
    (z : V) (hz : z ∈ H) (hu : ∀ v ∈ us, v.band.room ≤ u.band.room) :
    (balanced H (us ++ [u]) z).card =
      if gate (ht H) us u z then (lists H us).card -
        (if u.band.punctured then (balanced H us z).card else 0) else 0 := by
  rw [closing_image H us u z hz hu]
  split
  · rw [Finset.card_image_of_injective _ (cap_injective z)]
    split
    next hp =>
      have he : usable H us u z = lists H us \ balanced H us z := by
        ext xs
        simp [usable, balanced, hp]
        tauto
      rw [he, balanced, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    next hp => simp [usable, hp]
  · rfl

end Ramification
